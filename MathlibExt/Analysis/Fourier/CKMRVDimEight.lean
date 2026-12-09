/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVComplexTools
public import MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay
public import MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
public import MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries
public import MathlibExt.Analysis.Fourier.RadialGaussianDensity

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# CKMRV radial Fourier interpolation in dimension 8

This module proves `ckmrv_dimEight : CKMRV 8 1`, constructing the `+1` and `-1` radial Schwartz
Fourier eigenfunction interpolation bases `(a_{±, n}, b_{±, n})_{n ≥ 1}` on `ℝ⁸` with polynomial
Schwartz seminorm growth and establishing pointwise reproduction of every real Gaussian
`gaussianSchwartz 8 t ht` (`t > 0`), then closing `CKMRV 8 1` via
`RadialGaussianDensity.ckmrv_of_eigen_bases_and_gaussian_reproduction`.
-/

open Complex Real Filter Topology MeasureTheory
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup SlashInvariantForm
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt imPt_im
open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpReduction
open MathlibExt.Analysis.Fourier.RadialGaussianDensity
open MathlibExt.Analysis.Fourier.CKMRVContourTools
open MathlibExt.Analysis.Fourier.CKMRVModularTools
open MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
open MathlibExt.Analysis.Fourier.CKMRVComplexTools
open scoped Real Topology MatrixGroups Manifold UpperHalfPlane FourierTransform SchwartzMap
open scoped ContDiff

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVDimEight

@[expose] public section

private abbrev E8 := EuclideanSpace ℝ (Fin 8)

/-! Section 1 (dimension-free complex-analysis tools) lives in `CKMRVComplexTools`. -/

/-! ### Section 2: Unified `+1`/`-1` sector kernel interface -/

section SectorInterface

/-- Tag for the `+1` and `-1` Fourier eigenfunction sectors in dimension 8. -/
private inductive Sector
  | plus
  | minus
  deriving DecidableEq

private def Sector.sign : Sector → ℂ
  | .plus => 1
  | .minus => -1

private lemma Sector.sign_sq (s : Sector) : s.sign ^ 2 = 1 := by
  cases s <;> norm_num [Sector.sign]

private lemma Sector.sign_cases (s : Sector) : s.sign = 1 ∨ s.sign = -1 := by
  cases s <;> simp [Sector.sign]

private def Sector.phi : Sector → ℍ → ℍ → ℂ
  | .plus => PhiPlus
  | .minus => PhiMinus

private def Sector.Aker : Sector → ℍ → ℍ → ℂ
  | .plus => APlusKer
  | .minus => AMinusKer

private def Sector.Bker : Sector → ℍ → ℍ → ℂ
  | .plus => BPlusKer
  | .minus => BMinusKer

private def Sector.g3 : Sector → ℍ → ℍ → ℂ
  | .plus => g3Plus
  | .minus => g3Minus

private def Sector.g3B : Sector → ℍ → ℍ → ℂ
  | .plus => g3BPlus
  | .minus => g3BMinus

private def Sector.g3A (s : Sector) (τ z : ℍ) : ℂ :=
  s.sign * (z : ℂ) ^ 2 * s.Aker τ (ModularGroup.S • z)

private lemma Sector.g3_def (s : Sector) (τ z : ℍ) :
    s.g3 τ z = s.sign * (z : ℂ) ^ 2 * s.phi τ (ModularGroup.S • z) := by
  cases s <;> simp [Sector.g3, Sector.sign, Sector.phi, g3Plus, g3Minus]

private lemma Sector.g3B_def (s : Sector) (τ z : ℍ) :
    s.g3B τ z = s.sign * (z : ℂ) ^ 2 * s.Bker τ (ModularGroup.S • z) := by
  cases s <;> simp [Sector.g3B, Sector.sign, Sector.Bker, g3BPlus, g3BMinus]

private lemma Sector.phi_eq (s : Sector) (τ z : ℍ) :
    s.phi τ z = s.Aker τ z + π * I * (τ : ℂ) * s.Bker τ z := by
  cases s <;> rfl

private lemma Sector.g3_eq (s : Sector) (τ z : ℍ) :
    s.g3 τ z = s.g3A τ z + π * I * (τ : ℂ) * s.g3B τ z := by
  rw [s.g3_def, s.g3B_def, Sector.g3A, s.phi_eq]; ring

private lemma Sector.Aker_tau_vadd_one (s : Sector) (τ z : ℍ) (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    s.Aker ((1 : ℝ) +ᵥ τ) z = s.Aker τ z := by
  cases s
  · exact APlusKer_tau_vadd_one τ z
  · exact AMinusKer_tau_vadd_one τ z hdisj

private lemma Sector.Bker_tau_vadd_one (s : Sector) (τ z : ℍ) :
    s.Bker ((1 : ℝ) +ᵥ τ) z = s.Bker τ z := by
  cases s
  · exact BPlusKer_tau_vadd_one τ z
  · exact BMinusKer_tau_vadd_one τ z

private lemma Sector.phi_tau_vadd_one (s : Sector) (τ z : ℍ) (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    s.phi ((1 : ℝ) +ᵥ τ) z = s.phi τ z + π * I * s.Bker τ z := by
  cases s
  · exact PhiPlus_tau_vadd_one τ z
  · exact PhiMinus_tau_vadd_one τ z hdisj

private lemma Sector.phi_tau_S_smul (s : Sector) (τ z : ℍ) :
    s.phi (ModularGroup.S • τ) z = -s.sign * (τ : ℂ) ^ 4 * s.phi τ z := by
  cases s
  · simpa [Sector.phi, Sector.sign] using PhiPlus_tau_S_smul τ z
  · simpa [Sector.phi, Sector.sign] using PhiMinus_tau_S_smul τ z

private lemma Sector.g3_tau_S_smul (s : Sector) (τ z : ℍ) :
    s.g3 (ModularGroup.S • τ) z = -s.sign * (τ : ℂ) ^ 4 * s.g3 τ z := by
  cases s
  · simpa [Sector.g3, Sector.sign] using g3Plus_tau_S_smul τ z
  · simpa [Sector.g3, Sector.sign] using g3Minus_tau_S_smul τ z

private lemma Sector.phi_z_vadd_one (s : Sector) (τ z : ℍ) :
    s.phi τ ((1 : ℝ) +ᵥ z) = s.sign * s.phi τ z := by
  cases s
  · simpa [Sector.phi, Sector.sign] using PhiPlus_z_vadd_one τ z
  · simpa [Sector.phi, Sector.sign] using PhiMinus_z_vadd_one τ z

private lemma Sector.g3_second_diff (s : Sector) (τ w : ℍ) :
    s.g3 τ ((1 : ℝ) +ᵥ w) + s.g3 τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3 τ w = 2 * s.phi τ w := by
  cases s
  · exact g3Plus_second_diff τ w
  · exact g3Minus_second_diff τ w

private lemma Sector.g3B_second_diff (s : Sector) (τ w : ℍ) :
    s.g3B τ ((1 : ℝ) +ᵥ w) + s.g3B τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3B τ w = 2 * s.Bker τ w := by
  cases s
  · exact g3BPlus_second_diff τ w
  · exact g3BMinus_second_diff τ w

private lemma Sector.g3A_second_diff (s : Sector) (τ w : ℍ) :
    s.g3A τ ((1 : ℝ) +ᵥ w) + s.g3A τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3A τ w = 2 * s.Aker τ w := by
  have h1 := s.g3_second_diff τ w
  have h2 := s.g3B_second_diff τ w
  rw [s.g3_eq, s.g3_eq, s.g3_eq, s.phi_eq] at h1
  linear_combination h1 - π * I * (τ : ℂ) * h2

private lemma Sector.exists_tendsto_phi_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.phi τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_PhiPlus_at_self h4 h6
  · exact exists_tendsto_PhiMinus_at_self h4 h6

private lemma Sector.exists_tendsto_phi_at_S (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.phi τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_PhiPlus_at_S h4 h6
  · exact exists_tendsto_PhiMinus_at_S h4 h6

private lemma Sector.exists_tendsto_Aker_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.Aker τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_APlusKer_at_self h4 h6
  · exact exists_tendsto_AMinusKer_at_self h4 h6

private lemma Sector.exists_tendsto_Bker_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.Bker τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_BPlusKer_at_self h4 h6
  · exact exists_tendsto_BMinusKer_at_self h4 h6

private lemma Sector.exists_tendsto_g3_at_self (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.g3 τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases s
  · simpa [Sector.g3] using exists_tendsto_g3Plus_sub_pole h4 h6 0
  · exact exists_tendsto_g3Minus_at_self h4 h6

private lemma Sector.exists_tendsto_g3_at_S (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.g3 τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_g3Plus_at_S h4 h6
  · exact exists_tendsto_g3Minus_at_S h4 h6

private lemma Sector.exists_tendsto_g3_sub_pole_pm_one (s : Sector) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) (m : ℤ) (hm : m = 1 ∨ m = -1) :
    ∃ L : ℂ, Tendsto (fun w => s.g3 τ (ofComplex w) -
        ((m : ℂ) / (π * I)) / (w - ((τ : ℂ) + (m : ℂ))))
      (𝓝[≠] ((τ : ℂ) + (m : ℂ))) (𝓝 L) := by
  cases s
  · exact exists_tendsto_g3Plus_sub_pole h4 h6 m
  · exact exists_tendsto_g3Minus_sub_pole_pm_one h4 h6 m hm

private lemma Sector.differentiableAt_kernels_z (s : Sector) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.Aker τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.Bker τ (ofComplex w)) (z : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.phi τ (ofComplex w)) (z : ℂ) := by
  have hd := differentiableAt_kernels_z_of_orbit_disjoint hdisj
  cases s
  · exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  · exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

private lemma Sector.differentiableAt_kernels_tau (s : Sector) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.Aker (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.Bker (ofComplex w) z) (τ : ℂ) ∧
    DifferentiableAt ℂ (fun w => s.phi (ofComplex w) z) (τ : ℂ) := by
  have hd := differentiableAt_kernels_tau_of_orbit_disjoint hdisj
  cases s
  · exact ⟨hd.1, hd.2.1, hd.2.2.1⟩
  · exact ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩

end SectorInterface

/-! ### Section 3: Complex Gaussians and rectangular / left-detour Schwartz operators -/

section ContourOperators

/-- Uniform polynomial-in-`z` Schwartz bound on `x ↦ cexp (π i z ‖x‖^2)` for `Im z > 0`. -/
private lemma exists_gaussianComplex_poly_bound (p q : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (z : ℂ), 0 < z.im → ∀ x : E8,
      ‖x‖ ^ p * ‖iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        C * (1 + ‖z‖) ^ d * (1 + z.im⁻¹) ^ d := by
  obtain ⟨d₀, K, hK, hbd⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let m : ℕ := p + d₀ * q
  let d : ℕ := max q m
  let C : ℝ := K * (1 + π) ^ q *
    ((2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * π⁻¹ ^ m))
  refine ⟨C, d, by positivity, fun z hz x => ?_⟩
  have h1 := hbd z hz x
  have h2 := poly_mul_exp_neg_quad_le m (mul_pos Real.pi_pos hz) (norm_nonneg x)
  have hxp : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ p := pow_le_pow_left₀ (norm_nonneg x) (by linarith) p
  have hpi_z : 1 + π * ‖z‖ ≤ (1 + π) * (1 + ‖z‖) := by nlinarith [Real.pi_pos, norm_nonneg z]
  have hpi_z_pow : (1 + π * ‖z‖) ^ q ≤ (1 + π) ^ q * (1 + ‖z‖) ^ q := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hpi_z q
  have hinv : 1 + (m.factorial : ℝ) * (π * z.im)⁻¹ ^ m ≤
      (1 + (m.factorial : ℝ) * π⁻¹ ^ m) * (1 + z.im⁻¹) ^ m := by
    rw [mul_inv, mul_pow]
    have hpow_le : z.im⁻¹ ^ m ≤ (1 + z.im⁻¹) ^ m :=
      pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (by linarith) m
    have h1_le : (1 : ℝ) ≤ (1 + z.im⁻¹) ^ m := one_le_pow₀ (by linarith [inv_pos.mpr hz])
    have hfac : (0 : ℝ) ≤ (m.factorial : ℝ) * π⁻¹ ^ m := by positivity
    nlinarith
  have hd1 : (1 + ‖z‖) ^ q ≤ (1 + ‖z‖) ^ d :=
    pow_le_pow_right₀ (by linarith [norm_nonneg z]) (le_max_left q m)
  have hd2 : (1 + z.im⁻¹) ^ m ≤ (1 + z.im⁻¹) ^ d :=
    pow_le_pow_right₀ (by linarith [inv_pos.mpr hz]) (le_max_right q m)
  calc ‖x‖ ^ p * ‖iteratedFDeriv ℝ q
        (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖
      ≤ (1 + ‖x‖) ^ p * (K * (1 + π * ‖z‖) ^ q * (1 + ‖x‖) ^ (d₀ * q) *
          Real.exp (-π * z.im * ‖x‖ ^ 2)) := by
        exact mul_le_mul hxp h1 (norm_nonneg _) (by positivity)
    _ = K * (1 + π * ‖z‖) ^ q *
          ((1 + ‖x‖) ^ m * Real.exp (-(π * z.im) * ‖x‖ ^ 2)) := by
        simp only [m, pow_add]; ring_nf
    _ ≤ K * ((1 + π) ^ q * (1 + ‖z‖) ^ q) *
          ((2 : ℝ) ^ m * (1 + (m.factorial : ℝ) * (π * z.im)⁻¹ ^ m)) := by
        gcongr
    _ ≤ K * ((1 + π) ^ q * (1 + ‖z‖) ^ d) *
          ((2 : ℝ) ^ m * ((1 + (m.factorial : ℝ) * π⁻¹ ^ m) * (1 + z.im⁻¹) ^ m)) := by
        gcongr
    _ ≤ K * ((1 + π) ^ q * (1 + ‖z‖) ^ d) *
          ((2 : ℝ) ^ m * ((1 + (m.factorial : ℝ) * π⁻¹ ^ m) * (1 + z.im⁻¹) ^ d)) := by
        gcongr
    _ = C * (1 + ‖z‖) ^ d * (1 + z.im⁻¹) ^ d := by simp only [C]; ring

/-- The complex radial Gaussian `x ↦ cexp (π i τ ‖x‖^2)` as a Schwartz function on `ℝ⁸`. -/
private def gaussianComplexSchwartz (τ : ℍ) : 𝓢(E8, ℂ) where
  toFun x := cexp (π * I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))
  smooth' := by
    have hq : ContDiff ℝ ∞ (fun x : E8 => ((‖x‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E8).1
    exact Complex.contDiff_exp.comp (contDiff_const.mul hq)
  decay' p q := by
    obtain ⟨C, d, _, hbd⟩ := exists_gaussianComplex_poly_bound p q
    exact ⟨C * (1 + ‖(τ : ℂ)‖) ^ d * (1 + τ.im⁻¹) ^ d, fun x => hbd (τ : ℂ) τ.im_pos x⟩

@[simp]
private lemma gaussianComplexSchwartz_apply (τ : ℍ) (x : E8) :
    gaussianComplexSchwartz τ x = cexp (π * I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := rfl

private lemma gaussianComplexSchwartz_radial (τ : ℍ) : Radial (gaussianComplexSchwartz τ) := by
  intro x y hxy; simp [gaussianComplexSchwartz_apply, hxy]

private lemma fourierCLM_gaussianComplexSchwartz (τ : ℍ) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (gaussianComplexSchwartz τ) =
      (((τ : ℂ) ^ 4)⁻¹) • gaussianComplexSchwartz (ModularGroup.S • τ) := by
  ext ξ
  rw [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe, smul_apply, smul_eq_mul,
    gaussianComplexSchwartz_apply]
  have hfun : (gaussianComplexSchwartz τ : E8 → ℂ) =
      fun x => cexp (π * I * (τ : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := rfl
  rw [hfun, fourier_gaussian_eight_mul 1 τ.im_pos ξ]
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]; simp
  rw [hS]
  have htau : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [show 4 * 1 = 4 by norm_num]
  congr 1; congr 1
  field_simp [htau]

/-- Pointwise vertical-ray integral `I_vert` of the rectangular contour operator at height `Y`. -/
private def TvertVal (s : Sector) (Y : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  -s.sign * I * ∫ u in Set.Ioi Y⁻¹,
    ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))

/-- Pointwise combined rays integral `I_rays = (e^{-πi r²} + e^{πi r²} - 2) * I_vert`. -/
private def TraysVal (s : Sector) (Y : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * TvertVal s Y φ r2

/-- Pointwise left horizontal segment integral `I_horL` at height `Y`. -/
private def ThorLVal (Y : ℝ) (g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  ∫ x in (-1 : ℝ)..0,
    g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))

/-- Pointwise right horizontal segment integral `I_horR` at height `Y`. -/
private def ThorRVal (Y : ℝ) (g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  -∫ x in (0 : ℝ)..1,
    g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))

/-- Pointwise upper imaginary-axis integral `I_up` starting at height `Y`. -/
private def TupVal (Y : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  2 * I * ∫ t in Set.Ioi Y,
    φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))

/-- Full pointwise rectangular contour operator `T_rect(s, Y, φ, g3)(r²)`. -/
private def TrectVal (s : Sector) (Y : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (TraysVal s Y φ r2 + ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupVal Y φ r2)

/-- Left-detoured version of `TvertVal` detouring `[Y⁻¹, Ytop]` to `Re w = -1/3`. -/
private def TvertDetourVal (s : Sector) (Y Ytop : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  let H : ℂ → ℂ := fun w =>
    -s.sign * (w ^ 4)⁻¹ * φ (ofComplex w) * cexp (π * I * (-w⁻¹) * (r2 : ℂ))
  (-(∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y⁻¹ : ℂ) * I)) +
    I * (∫ y in Y⁻¹..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I)) +
    (∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I))) +
  (-s.sign * I * ∫ u in Set.Ioi Ytop,
    ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))

/-- Left-detoured version of `TupVal` detouring `[Y, Ytop]` to `Re w = -1/3`. -/
private def TupDetourVal (Y Ytop : ℝ) (φ : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  let H : ℂ → ℂ := fun w => φ (ofComplex w) * cexp (π * I * w * (r2 : ℂ))
  2 * (-(∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y : ℂ) * I)) +
    I * (∫ y in Y..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I)) +
    (∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I))) +
  2 * I * ∫ t in Set.Ioi Ytop,
    φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))

/-- Integrability of `t^m * exp (-a * t)` on `Set.Ioi c` for `a > 0`, `c ≥ 0`. -/
private lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-a * t)) (Set.Ioi c) volume := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → t ^ m * Real.exp (-(a / 2) * t) ≤ M := by
    refine ⟨(m.factorial : ℝ) * (a / 2)⁻¹ ^ m, fun t ht => ?_⟩
    have hfac : (a / 2 * t) ^ m / (m.factorial : ℝ) ≤ Real.exp (a / 2 * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := a / 2 * t) (by positivity) (m + 1)
      exact (Finset.single_le_sum (fun i _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum
    have hpos_f : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hpos_a : (0 : ℝ) < (a / 2) ^ m := pow_pos (half_pos ha) m
    have hmul : (a / 2) ^ m * t ^ m ≤ (m.factorial : ℝ) * Real.exp (a / 2 * t) := by
      rw [← mul_pow]; linarith [(div_le_iff₀ hpos_f).mp hfac]
    have hdiv : t ^ m ≤ (m.factorial : ℝ) * (a / 2)⁻¹ ^ m * Real.exp (a / 2 * t) := by
      have h1 : t ^ m ≤ ((m.factorial : ℝ) * Real.exp (a / 2 * t)) / (a / 2) ^ m :=
        (le_div_iff₀ hpos_a).mpr (by linarith)
      calc t ^ m ≤ ((m.factorial : ℝ) * Real.exp (a / 2 * t)) / (a / 2) ^ m := h1
        _ = (m.factorial : ℝ) * (a / 2)⁻¹ ^ m * Real.exp (a / 2 * t) := by
            rw [inv_pow, div_eq_mul_inv]; ring
    calc t ^ m * Real.exp (-(a / 2) * t)
        ≤ ((m.factorial : ℝ) * (a / 2)⁻¹ ^ m * Real.exp (a / 2 * t)) *
            Real.exp (-(a / 2) * t) :=
          mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
      _ = (m.factorial : ℝ) * (a / 2)⁻¹ ^ m *
            (Real.exp (a / 2 * t) * Real.exp (-(a / 2) * t)) := by ring
      _ = (m.factorial : ℝ) * (a / 2)⁻¹ ^ m := by
          rw [← Real.exp_add, show a / 2 * t + -(a / 2) * t = 0 by ring, Real.exp_zero, mul_one]
  have hint_exp : IntegrableOn (fun t : ℝ => M * Real.exp (-(a / 2) * t)) (Set.Ioi c) volume :=
    (integrableOn_exp_mul_Ioi (show -(a / 2) < 0 by linarith) c).const_mul M
  refine hint_exp.mono'
    ((continuous_id.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := hc.trans (le_of_lt ht)
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp : Real.exp (-a * t) = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM t ht0) (Real.exp_nonneg _)

/-- Quantitative Schwartz-space constructor for the vertical-ray term
`x ↦ ∫ u in Ioi Y₀, ((u : ℂ)^4)⁻¹ * φ (i u) * cexp (π i (c + i / u) ‖x‖^2)`. -/
private lemma exists_schwartzMap_vertPiece {Y₀ C : ℝ} (hY₀ : 0 < Y₀) (hC : 0 ≤ C) (c : ℝ)
    {φ : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Y₀)))
    (hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y₀)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ u in Set.Ioi Y₀,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ u in Set.Ioi Y₀,
        (((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ)))) •
          iteratedFDeriv ℝ q
            (fun y : E8 => cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q π * C *
          ∫ u in Set.Ioi Y₀,
            Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q) := by
  let h₀ : ℝ → ℂ := fun u =>
    if ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) then
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ)))
    else 0
  let γ : ℝ → ℂ := fun u => (c : ℂ) + I / (u : ℂ)
  have hγ_im : ∀ u ∈ Set.Ioi Y₀, (γ u).im = u⁻¹ := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hY₀.trans hu
    simp only [γ, Complex.add_im, Complex.ofReal_im, zero_add]
    rw [div_eq_mul_inv, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hγ_norm : ∀ u ∈ Set.Ioi Y₀, ‖γ u‖ ≤ |c| + Y₀⁻¹ := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hY₀.trans hu
    calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
      _ = |c| + u⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hu0.le, one_div]
      _ ≤ |c| + Y₀⁻¹ := by gcongr; exact le_of_lt hu
  have hh₀_ae : h₀ =ᵐ[volume.restrict (Set.Ioi Y₀)]
      fun u => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) := by
    filter_upwards [hφ_bd] with u hu; simp only [h₀, hu, ↓reduceIte]
  have hh₀_meas : AEStronglyMeasurable h₀ (volume.restrict (Set.Ioi Y₀)) :=
    (((Complex.continuous_ofReal.pow 4).continuousOn.inv₀ fun u (hu : u ∈ Set.Ioi Y₀) =>
      pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')).aestronglyMeasurable
      measurableSet_Ioi).mul hφ_meas |>.congr hh₀_ae.symm
  have hh₀_bd : ∀ u ∈ Set.Ioi Y₀, ‖h₀ u‖ ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-π * u) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hY₀.trans hu
    simp only [h₀]
    split_ifs with h
    · rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      have huinv : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hu0.le)
          (inv_anti₀ hY₀ (le_of_lt hu)) 4
      calc (u ^ 4)⁻¹ * ‖φ (ofComplex (I * (u : ℂ)))‖
          ≤ Y₀⁻¹ ^ 4 * (C * Real.exp (-π * u)) :=
            mul_le_mul huinv h (norm_nonneg _) (by positivity)
        _ = Y₀⁻¹ ^ 4 * C * Real.exp (-π * u) := by ring
    · rw [norm_zero]; positivity
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi Y₀)) :=
    (continuousOn_const.add (continuousOn_const.div Complex.continuous_ofReal.continuousOn
      fun u (hu : u ∈ Set.Ioi Y₀) => Complex.ofReal_ne_zero.mpr
        (hY₀.trans hu).ne')).aestronglyMeasurable measurableSet_Ioi
  let w : ℝ → ℝ := fun u => Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioi Y₀)) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  obtain ⟨f, hf_eq, hf_rad, hf_deriv, hf_sem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := w) measurableSet_Ioi hh₀_meas hγ_meas
      (fun u hu => by rw [hγ_im u hu]; exact inv_pos.mpr (hY₀.trans hu))
      (fun p q => by
        let M : ℝ := Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ p
        have hint : IntegrableOn (fun u : ℝ => M * (Real.exp (-π * u) + u ^ q * Real.exp (-π * u)))
            (Set.Ioi Y₀) volume :=
          ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).add
            (integrableOn_pow_mul_exp_neg_Ioi q Real.pi_pos hY₀.le)).const_mul M
        refine hint.mono' ?_ ?_
        · exact ((hh₀_meas.norm.mul
            (((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p))).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : (0 : ℝ) < u := hY₀.trans hu
          rw [Real.norm_of_nonneg (by
            have : 0 < (γ u).im := by rw [hγ_im u hu]; exact inv_pos.mpr hu0
            positivity)]
          have h1 := hh₀_bd u hu
          have h2 : (1 + π * ‖γ u‖) ^ p ≤ (1 + π * (|c| + Y₀⁻¹)) ^ p :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) p
          rw [hγ_im u hu, inv_inv]
          calc ‖h₀ u‖ * (1 + π * ‖γ u‖) ^ p * (1 + u ^ q)
              ≤ (Y₀⁻¹ ^ 4 * C * Real.exp (-π * u)) * (1 + π * (|c| + Y₀⁻¹)) ^ p *
                  (1 + u ^ q) := by
                gcongr
            _ = M * (Real.exp (-π * u) + u ^ q * Real.exp (-π * u)) := by simp only [M]; ring)
      Real.pi_pos
      (fun q => by
        have hint : IntegrableOn (fun u : ℝ =>
            Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u))
            (Set.Ioi Y₀) volume :=
          (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).const_mul _
        refine hint.mono' ?_ ?_
        · exact hw_meas.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hw0 : 0 ≤ w u := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ u‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) q
          calc w u * (1 + π * ‖γ u‖) ^ q
              ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
                simp only [w]; gcongr
            _ = Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u) := by ring)
      (fun u hu r hr => by
        have hu0 : (0 : ℝ) < u := hY₀.trans hu
        rw [hγ_im u hu]
        have hamgm : π * r ≤ (π / 2) * u + π * u⁻¹ * r ^ 2 := by
          have h1 : 2 * r ≤ u + r ^ 2 / u := by
            have hdiff : u + r ^ 2 / u - 2 * r = (u - r) ^ 2 / u := by
              field_simp [hu0.ne']; ring
            have hnn : 0 ≤ u + r ^ 2 / u - 2 * r := by rw [hdiff]; positivity
            linarith
          have h2 : r ≤ u / 2 + r ^ 2 / u := by
            have hnn : 0 ≤ r ^ 2 / u := by positivity
            linarith
          have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
          have h4 : π * (u / 2 + r ^ 2 / u) = (π / 2) * u + π * u⁻¹ * r ^ 2 := by
            rw [div_eq_mul_inv]; ring
          linarith
        have hexp : Real.exp (-π * u) * Real.exp (-π * u⁻¹ * r ^ 2) ≤
            Real.exp (-(π / 2) * u) * Real.exp (-π * r) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc ‖h₀ u‖ * Real.exp (-π * u⁻¹ * r ^ 2)
            ≤ (Y₀⁻¹ ^ 4 * C * Real.exp (-π * u)) * Real.exp (-π * u⁻¹ * r ^ 2) :=
              mul_le_mul_of_nonneg_right (hh₀_bd u hu) (Real.exp_nonneg _)
          _ = Y₀⁻¹ ^ 4 * C * (Real.exp (-π * u) * Real.exp (-π * u⁻¹ * r ^ 2)) := by ring
          _ ≤ Y₀⁻¹ ^ 4 * C * (Real.exp (-(π / 2) * u) * Real.exp (-π * r)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = w u * Real.exp (-π * r) := by simp only [w]; ring)
  refine ⟨f, fun x => ?_, hf_rad, fun q x => ?_, fun p q => ?_⟩
  · rw [hf_eq x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with u hu
    rw [hu]
  · rw [hf_deriv q x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with u hu
    rw [hu]
  · refine (hf_sem p q).trans ?_
    have hle : ∫ u in Set.Ioi Y₀, w u * (1 + π * ‖γ u‖) ^ q ≤
        C * ∫ u in Set.Ioi Y₀,
          Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u hu => ?_
      · have hint : IntegrableOn (fun u : ℝ =>
            Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u))
            (Set.Ioi Y₀) volume :=
          (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).const_mul _
        refine hint.mono' ?_ ?_
        · exact hw_meas.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hw0 : 0 ≤ w u := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ u‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) q
          calc w u * (1 + π * ‖γ u‖) ^ q
              ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
                simp only [w]; gcongr
            _ = Y₀⁻¹ ^ 4 * C * (1 + π * (|c| + Y₀⁻¹)) ^ q * Real.exp (-(π / 2) * u) := by ring
      · have hconst : (fun u : ℝ => C * (Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) *
            (1 + π * (|c| + Y₀⁻¹)) ^ q)) = fun u : ℝ =>
            (C * Y₀⁻¹ ^ 4 * (1 + π * (|c| + Y₀⁻¹)) ^ q) * Real.exp (-(π / 2) * u) := by
          ext u; ring
        rw [hconst]
        exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y₀).const_mul _
      · have h2 : (1 + π * ‖γ u‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
          pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm u hu) q
        calc w u * (1 + π * ‖γ u‖) ^ q
            ≤ Y₀⁻¹ ^ 4 * C * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by
              simp only [w]; gcongr
          _ = C * (Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q) := by ring
    have hconst_pos := schwartzGaussianConst_pos 8 p q Real.pi_pos
    calc schwartzGaussianConst 8 p q π * ∫ u in Set.Ioi Y₀, w u * (1 + π * ‖γ u‖) ^ q
        ≤ schwartzGaussianConst 8 p q π * (C * ∫ u in Set.Ioi Y₀,
            Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q) := by gcongr
      _ = schwartzGaussianConst 8 p q π * C * ∫ u in Set.Ioi Y₀,
            Y₀⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Y₀⁻¹)) ^ q := by ring

/-- Quantitative Schwartz-space constructor for the upper imaginary-axis piece
`x ↦ ∫ t in Ioi Y, φ (i t) * cexp (π i (i t) ‖x‖^2)`. -/
private lemma exists_schwartzMap_upPiece {Y C : ℝ} (hY : 0 < Y) (hC : 0 ≤ C) {φ : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ => φ (ofComplex (I * (t : ℂ))))
      (volume.restrict (Set.Ioi Y)))
    (hφ_bd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Y)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ t in Set.Ioi Y,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ t in Set.Ioi Y,
        φ (ofComplex (I * (t : ℂ))) •
          iteratedFDeriv ℝ q
            (fun y : E8 => cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * Y) * C *
          ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q) := by
  let h₀ : ℝ → ℂ := fun t =>
    if ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t) then
      φ (ofComplex (I * (t : ℂ)))
    else 0
  let γ : ℝ → ℂ := fun t => I * (t : ℂ)
  have hh₀_ae : h₀ =ᵐ[volume.restrict (Set.Ioi Y)] fun t => φ (ofComplex (I * (t : ℂ))) := by
    filter_upwards [hφ_bd] with t ht; simp only [h₀, ht, ↓reduceIte]
  have hh₀_meas : AEStronglyMeasurable h₀ (volume.restrict (Set.Ioi Y)) :=
    hφ_meas.congr hh₀_ae.symm
  have hh₀_bd : ∀ t ∈ Set.Ioi Y, ‖h₀ t‖ ≤ C * Real.exp (-π * t) := by
    intro t _; simp only [h₀]
    split_ifs with h
    · exact h
    · rw [norm_zero]; positivity
  have hγ_im : ∀ t : ℝ, (γ t).im = t := fun t => by simp [γ]
  have hγ_norm : ∀ t ∈ Set.Ioi Y, ‖γ t‖ = t := fun t ht => by
    simp [γ, Real.norm_of_nonneg (hY.trans ht).le]
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioi Y)) :=
    (continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable
  let w : ℝ → ℝ := fun t => C * Real.exp (-(π / 2) * t)
  have hint_poly : ∀ (a : ℝ) (ha : 0 < a) (m : ℕ),
      IntegrableOn (fun t : ℝ => Real.exp (-a * t) * (1 + π * t) ^ m) (Set.Ioi Y) volume := by
    intro a ha m
    have hle : ∀ t ∈ Set.Ioi Y,
        ‖Real.exp (-a * t) * (1 + π * t) ^ m‖ ≤
          (2 : ℝ) ^ m * (Real.exp (-a * t) + π ^ m * (t ^ m * Real.exp (-a * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := (hY.trans ht).le
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 + π * t) ^ m ≤ (2 : ℝ) ^ m * (1 + (π * t) ^ m) := by
        have hmax : 1 + π * t ≤ 2 * max 1 (π * t) := by
          linarith [le_max_left 1 (π * t), le_max_right 1 (π * t)]
        calc (1 + π * t) ^ m ≤ (2 * max 1 (π * t)) ^ m :=
              pow_le_pow_left₀ (by positivity) hmax m
          _ = 2 ^ m * (max 1 (π * t)) ^ m := mul_pow _ _ _
          _ ≤ 2 ^ m * (1 + (π * t) ^ m) := by
              gcongr
              rcases le_total 1 (π * t) with hle' | hle'
              · rw [max_eq_right hle']; linarith
              · rw [max_eq_left hle', one_pow]
                linarith [show (0 : ℝ) ≤ (π * t) ^ m by positivity]
      rw [mul_pow] at h1
      calc Real.exp (-a * t) * (1 + π * t) ^ m
          ≤ Real.exp (-a * t) * ((2 : ℝ) ^ m * (1 + π ^ m * t ^ m)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = (2 : ℝ) ^ m * (Real.exp (-a * t) + π ^ m * (t ^ m * Real.exp (-a * t))) := by ring
    refine (((integrableOn_exp_mul_Ioi (show -a < 0 by linarith) Y).add
      ((integrableOn_pow_mul_exp_neg_Ioi m ha hY.le).const_mul (π ^ m))).const_mul (2 ^ m)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.add (continuous_const.mul continuous_id)).pow m)).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hle t ht
  obtain ⟨f, hf_eq, hf_rad, hf_deriv, hf_sem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := w) measurableSet_Ioi hh₀_meas hγ_meas
      (fun t ht => by rw [hγ_im]; exact hY.trans ht)
      (fun p q => by
        refine ((hint_poly π Real.pi_pos p).const_mul (C * (1 + Y⁻¹ ^ q))).mono' ?_ ?_
        · exact ((hh₀_meas.norm.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p)).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := hY.trans ht
          rw [hγ_im, hγ_norm t ht, Real.norm_of_nonneg (by positivity)]
          have hinv : t⁻¹ ^ q ≤ Y⁻¹ ^ q :=
            pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) (inv_anti₀ hY (le_of_lt ht)) q
          calc ‖h₀ t‖ * (1 + π * t) ^ p * (1 + t⁻¹ ^ q)
              ≤ (C * Real.exp (-π * t)) * (1 + π * t) ^ p * (1 + Y⁻¹ ^ q) := by
                gcongr; exact hh₀_bd t ht
            _ = C * (1 + Y⁻¹ ^ q) * (Real.exp (-π * t) * (1 + π * t) ^ p) := by ring)
      (mul_pos Real.pi_pos hY)
      (fun q => by
        refine ((hint_poly (π / 2) (half_pos Real.pi_pos) q).const_mul C).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [w, hγ_norm t ht]; ring)
      (fun t ht r hr => by
        rw [hγ_im]
        have hsq : r ≤ 1 / 2 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
        have h1 : π * Y * r ≤ (π / 2) * t + π * t * r ^ 2 := by
          have h2 : π * Y * r ≤ π * Y * (1 / 2 + r ^ 2) := by gcongr
          have h3 : π * Y * (1 / 2 + r ^ 2) ≤ π * t * (1 / 2 + r ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt ht) Real.pi_pos.le)
              (by positivity)
          linarith
        have hexp : Real.exp (-π * t) * Real.exp (-π * t * r ^ 2) ≤
            Real.exp (-(π / 2) * t) * Real.exp (-(π * Y) * r) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        calc ‖h₀ t‖ * Real.exp (-π * t * r ^ 2)
            ≤ (C * Real.exp (-π * t)) * Real.exp (-π * t * r ^ 2) :=
              mul_le_mul_of_nonneg_right (hh₀_bd t ht) (Real.exp_nonneg _)
          _ = C * (Real.exp (-π * t) * Real.exp (-π * t * r ^ 2)) := by ring
          _ ≤ C * (Real.exp (-(π / 2) * t) * Real.exp (-(π * Y) * r)) :=
              mul_le_mul_of_nonneg_left hexp hC
          _ = w t * Real.exp (-(π * Y) * r) := by simp only [w]; ring)
  refine ⟨f, fun x => ?_, hf_rad, fun q x => ?_, fun p q => ?_⟩
  · rw [hf_eq x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with t ht
    rw [ht]
    congr 1; congr 1
    simp only [γ]; ring_nf; rw [Complex.I_sq]; ring
  · rw [hf_deriv q x]
    refine integral_congr_ae ?_
    filter_upwards [hh₀_ae] with t ht
    rw [ht]
  · refine (hf_sem p q).trans ?_
    have heq : (∫ t in Set.Ioi Y, w t * (1 + π * ‖γ t‖) ^ q) =
        C * ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [w, hγ_norm t ht]; ring
    rw [heq, mul_assoc]

/-- Quantitative Schwartz-space constructor for a horizontal segment integral
`x ↦ ∫ s in a..b, h s * cexp (π i (s + i Y) ‖x‖^2)`. -/
private lemma exists_schwartzMap_horPiece {a b Y C : ℝ} (hab : a ≤ b) (hY : 0 < Y) (hC : 0 ≤ C)
    {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioc a b)))
    (hh_bd : ∀ s ∈ Set.Ioc a b, ‖h s‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ s in a..b,
        h s * cexp (π * I * ((s : ℂ) + (Y : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ s in a..b,
        h s • iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * ((s : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * Y) *
          (b - a) * C * Real.exp (π * Y) * (1 + π * (max |a| |b| + Y)) ^ q) := by
  let γ : ℝ → ℂ := fun s => (s : ℂ) + (Y : ℂ) * I
  let Mγ : ℝ := max |a| |b| + Y
  have hγ_im : ∀ s : ℝ, (γ s).im = Y := fun s => by simp [γ]
  have hγ_norm : ∀ s ∈ Set.Ioc a b, ‖γ s‖ ≤ Mγ := by
    intro s hs
    have hs_abs : |s| ≤ max |a| |b| := by
      rw [abs_le]
      have ha1 : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hb1 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      exact ⟨by linarith [hs.1], hs.2.trans hb1⟩
    calc ‖(s : ℂ) + (Y : ℂ) * I‖ ≤ ‖(s : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
      _ = |s| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
      _ ≤ Mγ := by linarith
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc a b)) :=
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
  let w : ℝ → ℝ := fun _ => C * Real.exp (π * Y)
  obtain ⟨f, hf_eq, hf_rad, hf_deriv, hf_sem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := w) measurableSet_Ioc hh_meas hγ_meas
      (fun s _ => by rw [hγ_im]; exact hY)
      (fun p q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * (1 + π * Mγ) ^ p * (1 + Y⁻¹ ^ q))).mono' ?_ ?_
        · exact ((hh_meas.norm.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p)).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [hγ_im, Real.norm_of_nonneg (by positivity)]
          have h1 := hh_bd s hs
          have h2 : (1 + π * ‖γ s‖) ^ p ≤ (1 + π * Mγ) ^ p :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) p
          gcongr)
      (mul_pos Real.pi_pos hY)
      (fun q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * Real.exp (π * Y) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
        · exact aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hw0 : 0 ≤ w s := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ s‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) q
          simp only [w]; gcongr)
      (fun s hs r _ => by
        rw [hγ_im]
        have hsq : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
        have hπY : 0 < π * Y := mul_pos Real.pi_pos hY
        have hexp : Real.exp (-π * Y * r ^ 2) ≤ Real.exp (π * Y) * Real.exp (-(π * Y) * r) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc ‖h s‖ * Real.exp (-π * Y * r ^ 2)
            ≤ C * (Real.exp (π * Y) * Real.exp (-(π * Y) * r)) :=
              mul_le_mul (hh_bd s hs) hexp (Real.exp_nonneg _) hC
          _ = w s * Real.exp (-(π * Y) * r) := by simp only [w]; ring)
  refine ⟨f, fun x => ?_, hf_rad, fun q x => ?_, fun p q => ?_⟩
  · rw [intervalIntegral.integral_of_le hab]; exact hf_eq x
  · rw [intervalIntegral.integral_of_le hab]; exact hf_deriv q x
  · refine (hf_sem p q).trans ?_
    have hle : ∫ s in Set.Ioc a b, w s * (1 + π * ‖γ s‖) ^ q ≤
        (b - a) * (C * Real.exp (π * Y) * (1 + π * Mγ) ^ q) := by
      have hint_w : IntegrableOn (fun s => w s * (1 + π * ‖γ s‖) ^ q) (Set.Ioc a b) volume := by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * Real.exp (π * Y) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
        · exact aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hw0 : 0 ≤ w s := by simp only [w]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ s‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) q
          simp only [w]; gcongr
      calc ∫ s in Set.Ioc a b, w s * (1 + π * ‖γ s‖) ^ q
          ≤ ∫ _ in Set.Ioc a b, C * Real.exp (π * Y) * (1 + π * Mγ) ^ q := by
            refine setIntegral_mono_on hint_w (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun s hs => ?_
            simp only [w]
            have h2 : (1 + π * ‖γ s‖) ^ q ≤ (1 + π * Mγ) ^ q :=
              pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm s hs) q
            gcongr
        _ = (b - a) * (C * Real.exp (π * Y) * (1 + π * Mγ) ^ q) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
    have hconst_pos := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hY)
    calc schwartzGaussianConst 8 p q (π * Y) * ∫ s in Set.Ioc a b, w s * (1 + π * ‖γ s‖) ^ q
        ≤ schwartzGaussianConst 8 p q (π * Y) *
            ((b - a) * (C * Real.exp (π * Y) * (1 + π * Mγ) ^ q)) := by gcongr
      _ = schwartzGaussianConst 8 p q (π * Y) *
            (b - a) * C * Real.exp (π * Y) * (1 + π * Mγ) ^ q := by ring

/-- Quantitative Schwartz-space constructor for `TrectVal s Y φ g3`: returns `f : 𝓢(E8, ℂ)` with
explicit seminorm constant `K Y p q` independent of `(s, φ, g3, C)`. -/
private lemma exists_schwartzMap_Trect (s : Sector) {Y C : ℝ} (hY : 0 < Y) (hC : 0 ≤ C)
    {φ g3 : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (min Y⁻¹ Y))))
    (hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (min Y⁻¹ Y))),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = TrectVal s Y φ g3 (‖x‖ ^ 2)) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        (2 * schwartzGaussianConst 8 p q π *
            (∫ u in Set.Ioi Y⁻¹,
              (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) +
          schwartzGaussianConst 8 p q (π * Y) *
            Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
          schwartzGaussianConst 8 p q (π * Y) *
            (∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q)) * C) := by
  have hsub_inv : Set.Ioi Y⁻¹ ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  have hφ_meas_inv := hφ_meas.mono_set hsub_inv
  have hφ_bd_inv : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y⁻¹)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) :=
    ae_restrict_of_ae_restrict_of_subset hsub_inv hφ_bd
  have hφ_meas_Y := hφ_meas.mono_set hsub_Y
  have hφ_bd_Y : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Y)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t) :=
    ae_restrict_of_ae_restrict_of_subset hsub_Y hφ_bd
  obtain ⟨fvM, hfvM_eq, hfvM_rad, _, hfvM_sem⟩ :=
    exists_schwartzMap_vertPiece (inv_pos.mpr hY) hC (-1) hφ_meas_inv hφ_bd_inv
  obtain ⟨fvP, hfvP_eq, hfvP_rad, _, hfvP_sem⟩ :=
    exists_schwartzMap_vertPiece (inv_pos.mpr hY) hC 1 hφ_meas_inv hφ_bd_inv
  obtain ⟨fv0, hfv0_eq, hfv0_rad, _, hfv0_sem⟩ :=
    exists_schwartzMap_vertPiece (inv_pos.mpr hY) hC 0 hφ_meas_inv hφ_bd_inv
  obtain ⟨fup, hfup_eq, hfup_rad, _, hfup_sem⟩ :=
    exists_schwartzMap_upPiece hY hC hφ_meas_Y hφ_bd_Y
  have hmap_shift : ∀ (a b c : ℝ),
      Measure.map (fun x : ℝ => x + c) (volume.restrict (Set.Ioc a b)) =
        volume.restrict (Set.Ioc (a + c) (b + c)) := by
    intro a b c
    ext s hs
    have hmc : Measurable (fun x : ℝ => x + c) := measurable_add_const c
    rw [Measure.map_apply hmc hs, Measure.restrict_apply (hmc hs), Measure.restrict_apply hs]
    have hpre : (fun x : ℝ => x + c) ⁻¹' s ∩ Set.Ioc a b =
        (fun x : ℝ => x + c) ⁻¹' (s ∩ Set.Ioc (a + c) (b + c)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply hmc (hs.inter measurableSet_Ioc),
      MeasureTheory.map_add_right_eq_self]
  have hL_meas : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1) 0)) := by
    have hmeas_shift : QuasiMeasurePreserving (fun x : ℝ => x + 1)
        (volume.restrict (Set.Ioc (-1) 0)) (volume.restrict (Set.Icc (-1) 1)) := by
      refine ⟨(measurable_add_const 1).aemeasurable, ?_⟩
      rw [hmap_shift (-1) 0 1, show (-1 : ℝ) + 1 = 0 by norm_num, zero_add]
      exact (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))
        le_rfl).absolutelyContinuous
    exact hg3_meas.comp_quasiMeasurePreserving hmeas_shift
  have hR_meas : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc 0 1)) := by
    have hmeas_shift : QuasiMeasurePreserving (fun x : ℝ => x - 1)
        (volume.restrict (Set.Ioc 0 1)) (volume.restrict (Set.Icc (-1) 1)) := by
      refine ⟨(measurable_sub_const 1).aemeasurable, ?_⟩
      have hmap : Measure.map (fun x : ℝ => x - 1) (volume.restrict (Set.Ioc 0 1)) =
          volume.restrict (Set.Ioc (-1) 0) := by
        simpa [sub_eq_add_neg] using hmap_shift 0 1 (-1)
      rw [hmap]
      exact (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
        le_rfl).absolutelyContinuous
    exact hg3_meas.comp_quasiMeasurePreserving hmeas_shift
  obtain ⟨fL, hfL_eq, hfL_rad, _, hfL_sem⟩ :=
    exists_schwartzMap_horPiece (by norm_num : (-1 : ℝ) ≤ 0) hY hC hL_meas
      (fun x hx => hg3_bd (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fR, hfR_eq, hfR_rad, _, hfR_sem⟩ :=
    exists_schwartzMap_horPiece (by norm_num : (0 : ℝ) ≤ 1) hY hC hR_meas
      (fun x hx => hg3_bd (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let f : 𝓢(E8, ℂ) :=
    (1 / 2 : ℂ) • ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup)
  refine ⟨f, fun x => ?_, ?_, fun p q => ?_⟩
  · have hcexp_vert : ∀ (c : ℝ) (u : ℝ), (0 : ℝ) < u →
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c u hu
      rw [← Complex.exp_add]
      congr 1
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      field_simp [hu0]; ring_nf; rw [Complex.I_sq]; ring
    have hfv_rel : ∀ c : ℝ,
        (∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
        cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hcexp_vert c u ((inv_pos.mpr hY).trans hu)]; ring
    simp only [f, TrectVal, TraysVal, TvertVal, ThorLVal, ThorRVal, TupVal, smul_apply, add_apply,
      sub_apply, smul_eq_mul, hfvM_eq, hfvP_eq, hfv0_eq, hfL_eq, hfR_eq, hfup_eq, hfv_rel]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, mul_neg, neg_mul, mul_one]
    ring
  · intro x y hxy
    simp only [f, smul_apply, add_apply, sub_apply, smul_eq_mul]
    rw [hfvM_rad x y hxy, hfvP_rad x y hxy, hfv0_rad x y hxy, hfL_rad x y hxy, hfR_rad x y hxy,
      hfup_rad x y hxy]
  · have hsign : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2I : ‖(2 * I : ℂ)‖ = 2 := by simp
    have hsi : ‖(-s.sign * I : ℂ)‖ = 1 := by rw [norm_mul, norm_neg, hsign, Complex.norm_I, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hsem_f : SchwartzMap.seminorm ℝ p q f ≤
        (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
      have hsub_le : ∀ a b : 𝓢(E8, ℂ),
          SchwartzMap.seminorm ℝ p q (a - b) ≤
            SchwartzMap.seminorm ℝ p q a + SchwartzMap.seminorm ℝ p q b := fun a b => by
        rw [sub_eq_add_neg]
        exact (map_add_le_add _ a (-b)).trans (by rw [map_neg_eq_map])
      have hsmul_eq : ∀ (c : ℂ) (g : 𝓢(E8, ℂ)),
          SchwartzMap.seminorm ℝ p q (c • g) = ‖c‖ * SchwartzMap.seminorm ℝ p q g := fun c g => by
        rw [seminorm_real_eq_complex, seminorm_real_eq_complex, map_smul_eq_mul]
      calc SchwartzMap.seminorm ℝ p q f
          = (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup) := by
            rw [hsmul_eq, hhalf]
        _ ≤ (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR) +
              SchwartzMap.seminorm ℝ p q ((2 * I) • fup)) := by
            gcongr; exact map_add_le_add _ _ _
        _ ≤ (1 / 2 : ℝ) * ((SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL) +
              SchwartzMap.seminorm ℝ p q fR) + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            gcongr
            · exact hsub_le _ _
            · rw [hsmul_eq, h2I]
        _ ≤ (1 / 2 : ℝ) * (((SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0)) + SchwartzMap.seminorm ℝ p q fL) +
              SchwartzMap.seminorm ℝ p q fR) + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            gcongr; exact map_add_le_add _ _ _
        _ ≤ (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
              2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
              SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            have hv : SchwartzMap.seminorm ℝ p q ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0)) ≤
                SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
                  2 * SchwartzMap.seminorm ℝ p q fv0 := by
              rw [hsmul_eq, hsi, one_mul]
              calc SchwartzMap.seminorm ℝ p q (fvM + fvP - (2 : ℂ) • fv0)
                  ≤ SchwartzMap.seminorm ℝ p q (fvM + fvP) +
                      SchwartzMap.seminorm ℝ p q ((2 : ℂ) • fv0) := hsub_le _ _
                _ ≤ (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP) +
                      2 * SchwartzMap.seminorm ℝ p q fv0 := by
                    gcongr
                    · exact map_add_le_add _ _ _
                    · rw [hsmul_eq, h2]
            linarith
    have hfv0_le : SchwartzMap.seminorm ℝ p q fv0 ≤
        schwartzGaussianConst 8 p q π * C *
          ∫ u in Set.Ioi Y⁻¹,
            (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q := by
      refine (hfv0_sem p q).trans ?_
      have hpos := schwartzGaussianConst_pos 8 p q Real.pi_pos
      have hmono : (∫ u in Set.Ioi Y⁻¹,
            (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|(0 : ℝ)| + (Y⁻¹)⁻¹)) ^ q) ≤
          ∫ u in Set.Ioi Y⁻¹,
            (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun u _ => ?_
        · have heq : (fun u : ℝ => (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) *
              (1 + π * (|(0 : ℝ)| + (Y⁻¹)⁻¹)) ^ q) = fun u =>
              ((Y⁻¹)⁻¹ ^ 4 * (1 + π * (|(0 : ℝ)| + (Y⁻¹)⁻¹)) ^ q) *
                Real.exp (-(π / 2) * u) := by ext u; ring
          rw [heq]; exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y⁻¹).const_mul _
        · have heq : (fun u : ℝ => (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) *
              (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) = fun u =>
              ((Y⁻¹)⁻¹ ^ 4 * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) *
                Real.exp (-(π / 2) * u) := by ext u; ring
          rw [heq]; exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) Y⁻¹).const_mul _
        · gcongr; simp
      gcongr
    have hfvM_le := hfvM_sem p q
    have hfvP_le := hfvP_sem p q
    have hfL_le := hfL_sem p q
    have hfR_le := hfR_sem p q
    have hfup_le := hfup_sem p q
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
      sub_neg_eq_add, zero_add, sub_zero, mul_one] at hfvM_le hfvP_le hfL_le hfR_le
    let Iv : ℝ := ∫ u in Set.Ioi Y⁻¹,
      (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q
    let Iu : ℝ := ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q
    change SchwartzMap.seminorm ℝ p q f ≤
      (2 * schwartzGaussianConst 8 p q π * Iv +
        schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
        schwartzGaussianConst 8 p q (π * Y) * Iu) * C
    calc SchwartzMap.seminorm ℝ p q f
        ≤ (1 / 2 : ℝ) * (schwartzGaussianConst 8 p q π * C * Iv +
            schwartzGaussianConst 8 p q π * C * Iv +
            2 * (schwartzGaussianConst 8 p q π * C * Iv) +
            schwartzGaussianConst 8 p q (π * Y) * C * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
            schwartzGaussianConst 8 p q (π * Y) * C * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
            2 * (schwartzGaussianConst 8 p q (π * Y) * C * Iu)) := by linarith
      _ = (2 * schwartzGaussianConst 8 p q π * Iv +
            schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
            schwartzGaussianConst 8 p q (π * Y) * Iu) * C := by ring

/-- Zero-residue Cauchy detour equivalence for `TvertDetourVal = TvertVal`: if `φ ∘ ofComplex` is
holomorphic on an open neighborhood `V` of `[-1/3, 0] × [Y⁻¹, Ytop]` away from a finite set `s_fin`
of removable singularities inside `(-1/3, 0] × (Y⁻¹, Ytop)`, then `TvertDetourVal = TvertVal`. -/
private lemma TvertDetourVal_eq_TvertVal (s : Sector) {Y Ytop : ℝ} (hY : 0 < Y)
    (hYtop : Y⁻¹ < Ytop) {φ : ℍ → ℂ} {V : Set ℂ} {s_fin : Finset ℂ} (r2 : ℝ)
    (hV_open : IsOpen V)
    (hR_sub : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc Y⁻¹ Ytop ⊆ V)
    (hs_in : ∀ c ∈ s_fin, c.re ∈ Set.Ioc (-1 / 3 : ℝ) 0 ∧ c.im ∈ Set.Ioo Y⁻¹ Ytop)
    (hφ_diff : DifferentiableOn ℂ (fun w => φ (ofComplex w)) (V \ (s_fin : Set ℂ)))
    (hφ_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto (fun w => φ (ofComplex w)) (𝓝[≠] c) (𝓝 L))
    (hφ_int : IntegrableOn (fun u : ℝ =>
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y⁻¹) volume) :
    TvertDetourVal s Y Ytop φ r2 = TvertVal s Y φ r2 := by
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  let V' : Set ℂ := V ∩ upperHalfPlaneSet
  have hV'_open : IsOpen V' := hV_open.inter isOpen_upperHalfPlaneSet
  have hR_sub' : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc Y⁻¹ Ytop ⊆ V' := fun w hw =>
    ⟨hR_sub hw, lt_of_lt_of_le hYinv hw.2.1⟩
  let H : ℂ → ℂ := fun w =>
    -s.sign * (w ^ 4)⁻¹ * φ (ofComplex w) * cexp (π * I * (-w⁻¹) * (r2 : ℂ))
  have hH_diff : DifferentiableOn ℂ H (V' \ (s_fin : Set ℂ)) := by
    intro w ⟨⟨hwV, hwim⟩, hws⟩
    have hw0 : w ≠ 0 := fun h => by
      have : 0 < w.im := hwim; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
    have hd1 : DifferentiableWithinAt ℂ (fun u : ℂ => -s.sign * (u ^ 4)⁻¹) (V' \ ↑s_fin) w :=
      (differentiableWithinAt_const _).mul
        ((differentiableWithinAt_id.pow 4).inv (pow_ne_zero 4 hw0))
    have hd2 : DifferentiableWithinAt ℂ (fun u => φ (ofComplex u)) (V' \ ↑s_fin) w :=
      (hφ_diff w ⟨hwV, hws⟩).mono (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
    have hd3 : DifferentiableWithinAt ℂ (fun u : ℂ => cexp (π * I * (-u⁻¹) * (r2 : ℂ)))
        (V' \ ↑s_fin) w :=
      (((differentiableWithinAt_const _).mul (differentiableWithinAt_id.inv hw0).neg).mul
        (differentiableWithinAt_const _)).cexp
    exact (hd1.mul hd2).mul hd3
  have hH_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L) := by
    intro c hc
    have hc_im : 0 < c.im := hYinv.trans (hs_in c hc).2.1
    have hc0 : c ≠ 0 := fun h => by rw [h, Complex.zero_im] at hc_im; exact lt_irrefl 0 hc_im
    obtain ⟨L, hL⟩ := hφ_lim c hc
    have hc1 : ContinuousAt (fun u : ℂ => -s.sign * (u ^ 4)⁻¹) c :=
      continuousAt_const.mul ((continuousAt_id.pow 4).inv₀ (pow_ne_zero 4 hc0))
    have hc3 : ContinuousAt (fun u : ℂ => cexp (π * I * (-u⁻¹) * (r2 : ℂ))) c :=
      ((continuousAt_const.mul (continuousAt_id.inv₀ hc0).neg).mul continuousAt_const).cexp
    exact ⟨_, ((hc1.tendsto.mono_left nhdsWithin_le_nhds).mul hL).mul
      (hc3.tendsto.mono_left nhdsWithin_le_nhds)⟩
  -- Extend `H` holomorphically across `s_fin` on `V'`
  have hex_ext : ∀ (sf : Finset ℂ) {U : Set ℂ}, IsOpen U →
      DifferentiableOn ℂ H (U \ (sf : Set ℂ)) →
      (∀ c ∈ sf, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L)) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ w, w ∉ sf → G w = H w := by
    intro sf
    induction sf using Finset.induction_on with
    | empty => intro U _ hd _; exact ⟨H, by simpa using hd, fun _ _ => rfl⟩
    | @insert c sf' hnot ih =>
      intro U hU hd hlim
      have hU' : IsOpen (U \ {c}) := hU.sdiff isClosed_singleton
      have hd' : DifferentiableOn ℂ H ((U \ {c}) \ (sf' : Set ℂ)) :=
        hd.mono fun w hw => by
          simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hw ⊢
          exact ⟨hw.1.1, hw.1.2, hw.2⟩
      obtain ⟨G₁, hG₁_diff, hG₁_eq⟩ :=
        ih hU' hd' (fun x hx => hlim x (Finset.mem_insert_of_mem hx))
      obtain ⟨L, hL⟩ := hlim c (Finset.mem_insert_self c sf')
      by_cases hcU : c ∈ U
      · let G : ℂ → ℂ := Function.update G₁ c L
        have hG₁_tend : Tendsto G₁ (𝓝[≠] c) (𝓝 L) := by
          refine hL.congr' ?_
          have hopen : IsOpen ((sf' : Set ℂ)ᶜ) := sf'.finite_toSet.isClosed.isOpen_compl
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnot)] with w hw
          exact (hG₁_eq w hw).symm
        have hG_diff : DifferentiableOn ℂ G U := by
          rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hcU)]
          exact ⟨hG₁_diff.congr fun w hw => Function.update_of_ne hw.2 L G₁,
            continuousAt_update_same.mpr hG₁_tend⟩
        refine ⟨G, hG_diff, fun w hw => ?_⟩
        have hne : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c sf')
        have hns' : w ∉ sf' := fun h => hw (Finset.mem_insert_of_mem h)
        simp only [G]; rw [Function.update_of_ne hne, hG₁_eq w hns']
      · refine ⟨G₁, hG₁_diff.mono fun w hw => ⟨hw, fun h => hcU (h ▸ hw)⟩,
          fun w hw => hG₁_eq w fun h => hw (Finset.mem_insert_of_mem h)⟩
  obtain ⟨G, hG_diff, hG_eq⟩ := hex_ext s_fin hV'_open hH_diff hH_lim
  have hrect_sub : Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re ×ℂ
      Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im ⊆ V' := by
    have hre : Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re =
        Set.Icc (-1 / 3 : ℝ) 0 := by simp [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
    have him : Set.uIcc ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im =
        Set.Icc Y⁻¹ Ytop := by simp [Set.uIcc_of_le hYtop.le]
    rw [hre, him]; exact hR_sub'
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I) ((0 : ℂ) + (Ytop : ℂ) * I) (hG_diff.mono hrect_sub)
  have hzre : ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).re = -1 / 3 := by simp
  have hzim : ((-1 / 3 : ℂ) + (Y⁻¹ : ℂ) * I).im = Y⁻¹ := by simp
  have hwre : ((0 : ℂ) + (Ytop : ℂ) * I).re = 0 := by simp
  have hwim : ((0 : ℂ) + (Ytop : ℂ) * I).im = Ytop := by simp
  rw [hzre, hzim, hwre, hwim] at hcauchy
  simp only [smul_eq_mul, Complex.ofReal_inv] at hcauchy
  have hnot_bot : ∀ x : ℝ, (x : ℂ) + (Y⁻¹ : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.1; simp at this
  have hnot_top : ∀ x : ℝ, (x : ℂ) + (Ytop : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.2; simp at this
  have hnot_left : ∀ y : ℝ, (-1 / 3 : ℂ) + (y : ℂ) * I ∉ s_fin := fun y hy => by
    have := (hs_in _ hy).1.1; simp at this
  have hfin_right : ({u : ℝ | (0 : ℂ) + (u : ℂ) * I ∈ (s_fin : Set ℂ)}).Finite := by
    refine s_fin.finite_toSet.preimage fun u _ v _ huv => ?_
    have := congrArg Complex.im huv
    simpa using this
  have hae_right : ∀ᵐ (u : ℝ) ∂volume, (0 : ℂ) + (u : ℂ) * I ∉ s_fin := by
    rw [ae_iff]; simp only [not_not]; exact hfin_right.measure_zero volume
  have hG_bot : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Y⁻¹ : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y⁻¹ : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_bot x)
  have hG_top : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Ytop : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_top x)
  have hG_left : (∫ y in Y⁻¹..Ytop, G (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y in Y⁻¹..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ => by
      have : (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I) = (-1 / 3 : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [this, hG_eq _ (hnot_left y)]
  have hG_right : I * (∫ y in Y⁻¹..Ytop, G (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
      -s.sign * I * ∫ u in Set.Ioc Y⁻¹ Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) := by
    rw [intervalIntegral.integral_of_le hYtop.le, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_right] with u hu hnot_u
    have hu0 : (0 : ℝ) < u := hYinv.trans hu.1
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have h0 : ((0 : ℝ) : ℂ) + (u : ℂ) * I = (0 : ℂ) + (u : ℂ) * I := by simp
    rw [h0, hG_eq _ hnot_u]
    simp only [H, zero_add]
    have hmul : (u : ℂ) * I = I * (u : ℂ) := mul_comm _ _
    have hpow4 : ((u : ℂ) * I) ^ 4 = (u : ℂ) ^ 4 := by
      rw [mul_pow, show (I : ℂ) ^ 4 = 1 by calc (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num, mul_one]
    have harg : π * I * -((u : ℂ) * I)⁻¹ * (r2 : ℂ) = -π * (r2 : ℂ) / (u : ℂ) := by
      field_simp [huC, Complex.I_ne_zero]
    rw [hpow4, harg, hmul]; ring
  rw [hG_bot, hG_top, hG_left] at hcauchy
  have hsplit : (∫ u in Set.Ioi Y⁻¹,
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) =
      (∫ u in Set.Ioc Y⁻¹ Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) +
      (∫ u in Set.Ioi Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) := by
    have hunion : Set.Ioi Y⁻¹ = Set.Ioc Y⁻¹ Ytop ∪ Set.Ioi Ytop :=
      (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
    have hdisj : Disjoint (Set.Ioc Y⁻¹ Ytop) (Set.Ioi Ytop) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hφ_int.mono_set (Set.Ioc_subset_Ioi_self))
      (hφ_int.mono_set (Set.Ioi_subset_Ioi hYtop.le))]
  dsimp only [TvertDetourVal, TvertVal]
  rw [hsplit, mul_add]
  linear_combination -hcauchy + hG_right

/-- Zero-residue Cauchy detour equivalence for `TupDetourVal = TupVal`. -/
private lemma TupDetourVal_eq_TupVal {Y Ytop : ℝ} (hYtop : Y < Ytop)
    {φ : ℍ → ℂ} {V : Set ℂ} {s_fin : Finset ℂ} (r2 : ℝ)
    (hV_open : IsOpen V)
    (hR_sub : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc Y Ytop ⊆ V)
    (hs_in : ∀ c ∈ s_fin, c.re ∈ Set.Ioc (-1 / 3 : ℝ) 0 ∧ c.im ∈ Set.Ioo Y Ytop)
    (hφ_diff : DifferentiableOn ℂ (fun w => φ (ofComplex w)) (V \ (s_fin : Set ℂ)))
    (hφ_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto (fun w => φ (ofComplex w)) (𝓝[≠] c) (𝓝 L))
    (hφ_int : IntegrableOn (fun t : ℝ =>
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi Y) volume) :
    TupDetourVal Y Ytop φ r2 = TupVal Y φ r2 := by
  let H : ℂ → ℂ := fun w => φ (ofComplex w) * cexp (π * I * w * (r2 : ℂ))
  have hH_diff : DifferentiableOn ℂ H (V \ (s_fin : Set ℂ)) := fun w hw =>
    (hφ_diff w hw).mul
      (((differentiableWithinAt_const _).mul differentiableWithinAt_id).mul
        (differentiableWithinAt_const _)).cexp
  have hH_lim : ∀ c ∈ s_fin, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L) := by
    intro c hc
    obtain ⟨L, hL⟩ := hφ_lim c hc
    have hc2 : ContinuousAt (fun w : ℂ => cexp (π * I * w * (r2 : ℂ))) c :=
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).cexp
    exact ⟨_, hL.mul (hc2.tendsto.mono_left nhdsWithin_le_nhds)⟩
  have hex_ext : ∀ (sf : Finset ℂ) {U : Set ℂ}, IsOpen U →
      DifferentiableOn ℂ H (U \ (sf : Set ℂ)) →
      (∀ c ∈ sf, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L)) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ w, w ∉ sf → G w = H w := by
    intro sf
    induction sf using Finset.induction_on with
    | empty => intro U _ hd _; exact ⟨H, by simpa using hd, fun _ _ => rfl⟩
    | @insert c sf' hnot ih =>
      intro U hU hd hlim
      have hU' : IsOpen (U \ {c}) := hU.sdiff isClosed_singleton
      have hd' : DifferentiableOn ℂ H ((U \ {c}) \ (sf' : Set ℂ)) :=
        hd.mono fun w hw => by
          simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hw ⊢
          exact ⟨hw.1.1, hw.1.2, hw.2⟩
      obtain ⟨G₁, hG₁_diff, hG₁_eq⟩ :=
        ih hU' hd' (fun x hx => hlim x (Finset.mem_insert_of_mem hx))
      obtain ⟨L, hL⟩ := hlim c (Finset.mem_insert_self c sf')
      by_cases hcU : c ∈ U
      · let G : ℂ → ℂ := Function.update G₁ c L
        have hG₁_tend : Tendsto G₁ (𝓝[≠] c) (𝓝 L) := by
          refine hL.congr' ?_
          have hopen : IsOpen ((sf' : Set ℂ)ᶜ) := sf'.finite_toSet.isClosed.isOpen_compl
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnot)] with w hw
          exact (hG₁_eq w hw).symm
        have hG_diff : DifferentiableOn ℂ G U := by
          rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hcU)]
          exact ⟨hG₁_diff.congr fun w hw => Function.update_of_ne hw.2 L G₁,
            continuousAt_update_same.mpr hG₁_tend⟩
        refine ⟨G, hG_diff, fun w hw => ?_⟩
        have hne : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c sf')
        have hns' : w ∉ sf' := fun h => hw (Finset.mem_insert_of_mem h)
        simp only [G]; rw [Function.update_of_ne hne, hG₁_eq w hns']
      · refine ⟨G₁, hG₁_diff.mono fun w hw => ⟨hw, fun h => hcU (h ▸ hw)⟩,
          fun w hw => hG₁_eq w fun h => hw (Finset.mem_insert_of_mem h)⟩
  obtain ⟨G, hG_diff, hG_eq⟩ := hex_ext s_fin hV_open hH_diff hH_lim
  have hrect_sub : Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re ×ℂ
      Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im ⊆ V := by
    have hre : Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).re ((0 : ℂ) + (Ytop : ℂ) * I).re =
        Set.Icc (-1 / 3 : ℝ) 0 := by simp [Set.uIcc_of_le (by norm_num : (-1 / 3 : ℝ) ≤ 0)]
    have him : Set.uIcc ((-1 / 3 : ℂ) + (Y : ℂ) * I).im ((0 : ℂ) + (Ytop : ℂ) * I).im =
        Set.Icc Y Ytop := by simp [Set.uIcc_of_le hYtop.le]
    rw [hre, him]; exact hR_sub
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((-1 / 3 : ℂ) + (Y : ℂ) * I) ((0 : ℂ) + (Ytop : ℂ) * I) (hG_diff.mono hrect_sub)
  have hzre : ((-1 / 3 : ℂ) + (Y : ℂ) * I).re = -1 / 3 := by simp
  have hzim : ((-1 / 3 : ℂ) + (Y : ℂ) * I).im = Y := by simp
  have hwre : ((0 : ℂ) + (Ytop : ℂ) * I).re = 0 := by simp
  have hwim : ((0 : ℂ) + (Ytop : ℂ) * I).im = Ytop := by simp
  rw [hzre, hzim, hwre, hwim] at hcauchy
  simp only [smul_eq_mul] at hcauchy
  have hnot_bot : ∀ x : ℝ, (x : ℂ) + (Y : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.1; simp at this
  have hnot_top : ∀ x : ℝ, (x : ℂ) + (Ytop : ℂ) * I ∉ s_fin := fun x hx => by
    have := (hs_in _ hx).2.2; simp at this
  have hnot_left : ∀ y : ℝ, (-1 / 3 : ℂ) + (y : ℂ) * I ∉ s_fin := fun y hy => by
    have := (hs_in _ hy).1.1; simp at this
  have hfin_right : ({t : ℝ | (0 : ℂ) + (t : ℂ) * I ∈ (s_fin : Set ℂ)}).Finite := by
    refine s_fin.finite_toSet.preimage fun u _ v _ huv => ?_
    have := congrArg Complex.im huv
    simpa using this
  have hae_right : ∀ᵐ (t : ℝ) ∂volume, (0 : ℂ) + (t : ℂ) * I ∉ s_fin := by
    rw [ae_iff]; simp only [not_not]; exact hfin_right.measure_zero volume
  have hG_bot : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Y : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Y : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_bot x)
  have hG_top : (∫ x in (-1 / 3 : ℝ)..0, G ((x : ℂ) + (Ytop : ℂ) * I)) =
      ∫ x in (-1 / 3 : ℝ)..0, H ((x : ℂ) + (Ytop : ℂ) * I) :=
    intervalIntegral.integral_congr fun x _ => hG_eq _ (hnot_top x)
  have hG_left : (∫ y in Y..Ytop, G (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ y in Y..Ytop, H ((-1 / 3 : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ => by
      have : (((-1 / 3 : ℝ) : ℂ) + (y : ℂ) * I) = (-1 / 3 : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [this, hG_eq _ (hnot_left y)]
  have hG_right : I * (∫ y in Y..Ytop, G (((0 : ℝ) : ℂ) + (y : ℂ) * I)) =
      I * ∫ t in Set.Ioc Y Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)) := by
    rw [intervalIntegral.integral_of_le hYtop.le]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_right] with t _ hnot_t
    have h0 : ((0 : ℝ) : ℂ) + (t : ℂ) * I = (0 : ℂ) + (t : ℂ) * I := by simp
    rw [h0, hG_eq _ hnot_t]
    simp only [H, zero_add]
    have hmul : (t : ℂ) * I = I * (t : ℂ) := mul_comm _ _
    have harg : π * I * ((t : ℂ) * I) * (r2 : ℂ) = -π * (t : ℂ) * (r2 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [harg, hmul]
  rw [hG_bot, hG_top, hG_left] at hcauchy
  have hsplit : (∫ t in Set.Ioi Y,
      φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) =
      (∫ t in Set.Ioc Y Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) +
      (∫ t in Set.Ioi Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) := by
    have hunion : Set.Ioi Y = Set.Ioc Y Ytop ∪ Set.Ioi Ytop :=
      (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
    have hdisj : Disjoint (Set.Ioc Y Ytop) (Set.Ioi Ytop) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hφ_int.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int.mono_set (Set.Ioi_subset_Ioi hYtop.le))]
  dsimp only [TupDetourVal, TupVal]
  rw [hsplit, mul_add]
  linear_combination -2 * hcauchy + 2 * hG_right

/-- General height-shift identity for `TrectVal s Y₁ φ g3 r2 - TrectVal s Y₂ φ g3 r2`
(`0 < Y₁ < Y₂`) given the counterclockwise boundary integrals `resL`, `resR` of
`g3(z + 1) e^{πi z r²}` on `[-1, 0] × [Y₁, Y₂]` and `g3(z - 1) e^{πi z r²}` on
`[0, 1] × [Y₁, Y₂]`. -/
private lemma TrectVal_sub_eq_of_rect_integrals (s : Sector) {Y₁ Y₂ : ℝ}
    (hY₁ : 0 < Y₁) (hY₁₂ : Y₁ < Y₂) {φ g3 : ℍ → ℂ} {r2 : ℝ} {resL resR : ℂ}
    (hg3_def : ∀ z : ℍ, g3 z = s.sign * (z : ℂ) ^ 2 * φ (ModularGroup.S • z))
    (hsec : ∀ w : ℍ, g3 ((1 : ℝ) +ᵥ w) + g3 ((-1 : ℝ) +ᵥ w) - 2 * g3 w = 2 * φ w)
    (hφ_int_v : IntegrableOn (fun u : ℝ =>
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y₂⁻¹) volume)
    (hφ_int_u : IntegrableOn (fun t : ℝ =>
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi Y₁) volume)
    (hg3_int_L : IntervalIntegrable (fun y : ℝ =>
        g3 (ofComplex ((1 : ℂ) + (y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)))
      volume Y₁ Y₂)
    (hg3_int_R : IntervalIntegrable (fun y : ℝ =>
        g3 (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)))
      volume Y₁ Y₂)
    (hg3_int_0 : IntervalIntegrable (fun y : ℝ =>
        g3 (ofComplex ((y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)))
      volume Y₁ Y₂)
    (hrectL :
      ThorLVal Y₁ g3 r2 - ThorLVal Y₂ g3 r2 +
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) = resL)
    (hrectR :
      -ThorRVal Y₁ g3 r2 + ThorRVal Y₂ g3 r2 +
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in Y₁..Y₂, g3 (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) = resR) :
    TrectVal s Y₁ φ g3 r2 - TrectVal s Y₂ φ g3 r2 = (1 / 2 : ℂ) * (resL - resR) := by
  have hY₂ : 0 < Y₂ := hY₁.trans hY₁₂
  have hinv_lt : Y₂⁻¹ < Y₁⁻¹ := inv_strictAnti₀ hY₁ hY₁₂
  -- Change of variable `u = 1/y` on `(Y₂⁻¹, Y₁⁻¹]` in `TvertVal`
  have hvert_sub : TvertVal s Y₁ φ r2 - TvertVal s Y₂ φ r2 =
      -(I * ∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) := by
    have hunion : Set.Ioi Y₂⁻¹ = Set.Ioc Y₂⁻¹ Y₁⁻¹ ∪ Set.Ioi Y₁⁻¹ :=
      (Set.Ioc_union_Ioi_eq_Ioi hinv_lt.le).symm
    have hdisj : Disjoint (Set.Ioc Y₂⁻¹ Y₁⁻¹) (Set.Ioi Y₁⁻¹) := Set.Ioc_disjoint_Ioi le_rfl
    have hsplit := setIntegral_union hdisj measurableSet_Ioi
      (hφ_int_v.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int_v.mono_set (Set.Ioi_subset_Ioi hinv_lt.le))
    rw [← hunion] at hsplit
    have hdiff_v : TvertVal s Y₁ φ r2 - TvertVal s Y₂ φ r2 =
        s.sign * I * ∫ u in Y₂⁻¹..Y₁⁻¹,
          ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) := by
      simp only [TvertVal, hsplit, intervalIntegral.integral_of_le hinv_lt.le]; ring
    rw [hdiff_v]
    -- Substitute `u = y⁻¹` (`du = -y⁻² dy`)
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := Y₁) (b := Y₂) (f := fun y : ℝ => y⁻¹) (f' := fun y : ℝ => -(y ^ 2)⁻¹)
      (g := fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (continuousOn_inv₀.mono fun y hy => by
        rw [Set.uIcc_of_le hY₁₂.le] at hy; exact (hY₁.trans_le hy.1).ne')
      (fun y hy => hasDerivAt_inv (by rw [min_eq_left hY₁₂.le] at hy; exact (hY₁.trans hy.1).ne'))
      (fun y _ => neg_nonpos.mpr (by positivity))
    rw [intervalIntegral.integral_symm Y₁⁻¹ Y₂⁻¹, ← hsub, mul_neg]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hY₁₂.le] at hy
    have hy0 : 0 < y := hY₁.trans_le hy.1
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    let zy : ℍ := ⟨(y : ℂ) * I, by simpa using hy0⟩
    have hof_zy : ofComplex ((y : ℂ) * I) = zy :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
    have hS_zy : ModularGroup.S • zy = ofComplex (I * ((y⁻¹ : ℝ) : ℂ)) := by
      have him : 0 < (I * ((y⁻¹ : ℝ) : ℂ)).im := by simpa using inv_pos.mpr hy0
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ofComplex_apply_of_im_pos him,
        UpperHalfPlane.coe_mk]
      change (-((y : ℂ) * I))⁻¹ = I * ((y⁻¹ : ℝ) : ℂ)
      push_cast; field_simp [hyC, Complex.I_ne_zero]; simp [Complex.I_sq]
    rw [hof_zy, hg3_def zy, hS_zy]
    have hzy_sq : (zy : ℂ) ^ 2 = -((y : ℂ) ^ 2) := by
      change ((y : ℂ) * I) ^ 2 = _; rw [mul_pow, Complex.I_sq]; ring
    have harg : π * I * ((y : ℂ) * I) * (r2 : ℂ) = -π * (r2 : ℂ) / ((y⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [hyC]; ring_nf; rw [Complex.I_sq]; ring
    simp only [Function.comp_apply]
    rw [hzy_sq, harg, Complex.real_smul]
    push_cast
    field_simp [hyC]
  have hup_sub : TupVal Y₁ φ r2 - TupVal Y₂ φ r2 =
      2 * I * ∫ y in Y₁..Y₂, φ (ofComplex (I * (y : ℂ))) * cexp (-π * (y : ℂ) * (r2 : ℂ)) := by
    have hunion : Set.Ioi Y₁ = Set.Ioc Y₁ Y₂ ∪ Set.Ioi Y₂ :=
      (Set.Ioc_union_Ioi_eq_Ioi hY₁₂.le).symm
    have hdisj : Disjoint (Set.Ioc Y₁ Y₂) (Set.Ioi Y₂) := Set.Ioc_disjoint_Ioi le_rfl
    have hsplit := setIntegral_union hdisj measurableSet_Ioi
      (hφ_int_u.mono_set Set.Ioc_subset_Ioi_self)
      (hφ_int_u.mono_set (Set.Ioi_subset_Ioi hY₁₂.le))
    rw [← hunion] at hsplit
    simp only [TupVal, hsplit, intervalIntegral.integral_of_le hY₁₂.le]; ring
  have hshiftL : (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) =
      cexp (-π * I * (r2 : ℂ)) * ∫ y in Y₁..Y₂,
        g3 (ofComplex ((y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have he : cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) =
        cexp (-π * I * (r2 : ℂ)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [he]; ring
  have hshiftR : (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) =
      cexp (π * I * (r2 : ℂ)) * ∫ y in Y₁..Y₂,
        g3 (ofComplex ((y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have he : cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) =
        cexp (π * I * (r2 : ℂ)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [he]; ring
  have hcomb_int :
      (∫ y in Y₁..Y₂, g3 (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) +
      (∫ y in Y₁..Y₂, g3 (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
      2 * (∫ y in Y₁..Y₂, g3 (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) =
      2 * (∫ y in Y₁..Y₂, φ (ofComplex (I * (y : ℂ))) * cexp (-π * (y : ℂ) * (r2 : ℂ))) := by
    rw [← intervalIntegral.integral_add hg3_int_L hg3_int_R,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hg3_int_L.add hg3_int_R) (hg3_int_0.const_mul 2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hY₁₂.le] at hy
    have hy0 : 0 < y := hY₁.trans_le hy.1
    let wy : ℍ := ⟨(y : ℂ) * I, by simpa using hy0⟩
    have h0 : ofComplex ((y : ℂ) * I) = wy :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0)
    have h0' : ofComplex (I * (y : ℂ)) = wy := by
      rw [mul_comm]; exact h0
    have h1 : ofComplex ((1 : ℂ) + (y : ℂ) * I) = (1 : ℝ) +ᵥ wy := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0), UpperHalfPlane.coe_vadd]
      simp [wy]
    have hm1 : ofComplex ((-1 : ℂ) + (y : ℂ) * I) = (-1 : ℝ) +ᵥ wy := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy0), UpperHalfPlane.coe_vadd]
      simp [wy]
    have harg : π * I * ((y : ℂ) * I) * (r2 : ℂ) = -π * (y : ℂ) * (r2 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h0, h0', h1, hm1, harg]
    linear_combination hsec wy * cexp (-π * (y : ℂ) * (r2 : ℂ))
  rw [hshiftL] at hrectL
  rw [hshiftR] at hrectR
  simp only [TrectVal, TraysVal]
  linear_combination (1 / 2 : ℂ) * hrectL - (1 / 2 : ℂ) * hrectR +
    (1 / 2 : ℂ) * (cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * hvert_sub +
    (1 / 2 : ℂ) * hup_sub - (1 / 2 : ℂ) * I * hcomb_int

end ContourOperators

/-! ### Section 4: Holomorphic Schwartz families `F_s`, `B_s` on `{Im τ > 7/10}` and Fourier
eigenfunction identity -/

section UpperHalfStripFamily

/-- Continuous `ℝ`-linear evaluation of a continuous `q`-multilinear map at a vector tuple `v`. -/
private def evalMultilinear {q : ℕ} (v : Fin q → E8) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => E8) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i, ‖v i‖)
    fun L => by simpa [mul_comm] using L.le_opNorm v

@[simp]
private lemma evalMultilinear_apply {q : ℕ} (v : Fin q → E8)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin q => E8) ℂ) :
    evalMultilinear v L = L v := rfl

/-- Polynomial-in-`z` representation of the `q`-th Fréchet derivative of the complex Gaussian
`y ↦ cexp (π i z ‖y‖^2)` at `x` along `v`. -/
private lemma exists_poly_rep_iteratedFDeriv_gaussian :
    ∀ (q : ℕ) (v : Fin q → E8),
      ∃ (M : ℕ) (P : ℕ → E8 → ℂ),
        (∀ j, ContDiff ℝ ∞ (P j)) ∧
        ∀ (z : ℂ) (x : E8),
          iteratedFDeriv ℝ q
              (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v =
            (∑ j ∈ Finset.range M, z ^ j * P j x) *
              cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  intro q
  induction q with
  | zero =>
    intro v
    refine ⟨1, fun _ _ => 1, fun _ => contDiff_const, fun z x => ?_⟩
    simp [iteratedFDeriv_zero_apply]
  | succ q ih =>
    intro v
    obtain ⟨M, P, hP_sm, hP_eq⟩ := ih (Fin.tail v)
    let w : E8 := v 0
    let evL : (E8 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ w
    let P' : ℕ → E8 → ℂ := fun j y =>
      (if j < M then fderiv ℝ (P j) y w else 0) +
        (if 0 < j ∧ j ≤ M then
          π * I * (((2 : ℝ) * inner ℝ y w : ℝ) : ℂ) * P (j - 1) y
        else 0)
    have hP'_sm : ∀ j, ContDiff ℝ ∞ (P' j) := by
      intro j
      have h1 : ContDiff ℝ ∞ (fun y : E8 => if j < M then fderiv ℝ (P j) y w else 0) := by
        by_cases hj : j < M
        · simp only [hj, ↓reduceIte]
          have hd : ContDiff ℝ ∞ (fderiv ℝ (P j)) :=
            (hP_sm j).fderiv_right (by simp)
          exact evL.contDiff.comp hd
        · simp only [hj, ↓reduceIte]; exact contDiff_const
      have h2 : ContDiff ℝ ∞ (fun y : E8 =>
          if 0 < j ∧ j ≤ M then
            π * I * (((2 : ℝ) * inner ℝ y w : ℝ) : ℂ) * P (j - 1) y
          else 0) := by
        by_cases hj : 0 < j ∧ j ≤ M
        · simp only [hj]
          have hin : ContDiff ℝ ∞ (fun y : E8 => inner ℝ y w) := by
            have : (fun y : E8 => inner ℝ y w) = fun y => innerSL ℝ w y := by
              ext y; exact real_inner_comm w y
            rw [this]; exact (innerSL ℝ w).contDiff
          have hsc : ContDiff ℝ ∞ (fun y : E8 =>
              π * I * (((2 : ℝ) * inner ℝ y w : ℝ) : ℂ)) :=
            contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hin))
          exact hsc.mul (hP_sm (j - 1))
        · simp only [hj, ↓reduceIte]; exact contDiff_const
      exact h1.add h2
    refine ⟨M + 1, P', hP'_sm, fun z x => ?_⟩
    let g : E8 → ℂ := fun y => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))
    have hg_sm : ContDiff ℝ ∞ g :=
      Complex.contDiff_exp.comp
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (Function.hasTemperateGrowth_norm_sq E8).1))
    have hstep1 : iteratedFDeriv ℝ (q + 1) g x v =
        fderiv ℝ (fun y => iteratedFDeriv ℝ q g y (Fin.tail v)) x w := by
      rw [iteratedFDeriv_succ_apply_left]
      have hdq : DifferentiableAt ℝ (iteratedFDeriv ℝ q g) x :=
        (hg_sm.differentiable_iteratedFDeriv (m := q) (by exact_mod_cast ENat.natCast_lt_top q))
          |>.differentiableAt
      have hcomp : HasFDerivAt (fun y => evalMultilinear (Fin.tail v) (iteratedFDeriv ℝ q g y))
          ((evalMultilinear (Fin.tail v)).comp (fderiv ℝ (iteratedFDeriv ℝ q g) x)) x :=
        (evalMultilinear (Fin.tail v)).hasFDerivAt.comp x hdq.hasFDerivAt
      simpa [w, evalMultilinear_apply] using (congrArg (fun L => L w) hcomp.fderiv).symm
    have hfun_eq : (fun y => iteratedFDeriv ℝ q g y (Fin.tail v)) =
        fun y => (∑ j ∈ Finset.range M, z ^ j * P j y) * g y := by
      ext y; exact hP_eq z y
    rw [hstep1, hfun_eq]
    have hsum_fd : HasFDerivAt (fun y => ∑ j ∈ Finset.range M, z ^ j * P j y)
        (∑ j ∈ Finset.range M, z ^ j • fderiv ℝ (P j) x) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hdPj : HasFDerivAt (P j) (fderiv ℝ (P j) x) x :=
        ((hP_sm j).differentiable (by simp)).differentiableAt.hasFDerivAt
      exact hdPj.const_mul (z ^ j)
    have hnsq_fd : HasFDerivAt (fun y : E8 => ((‖y‖ ^ 2 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hexp_fd : HasFDerivAt g
        ((cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ))) •
          ((π * I * z) • (Complex.ofRealCLM.comp ((2 : ℕ) • innerSL ℝ x)))) x :=
      (hnsq_fd.const_mul (π * I * z)).cexp
    have hmul_fd := hsum_fd.mul hexp_fd
    change (fderiv ℝ ((fun y => ∑ j ∈ Finset.range M, z ^ j * P j y) * g) x) w = _
    rw [hmul_fd.fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hsum_split :
        (∑ j ∈ Finset.range (M + 1), z ^ j * P' j x) =
          (∑ j ∈ Finset.range M, z ^ j * fderiv ℝ (P j) x w) +
          (∑ j ∈ Finset.range M,
            z ^ j * P j x * (π * I * z * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ))) := by
      have hA : ∑ j ∈ Finset.range (M + 1),
          z ^ j * (if j < M then fderiv ℝ (P j) x w else 0) =
          ∑ j ∈ Finset.range M, z ^ j * fderiv ℝ (P j) x w := by
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj; simp [hj]
      have hB : ∑ j ∈ Finset.range (M + 1),
          z ^ j * (if 0 < j ∧ j ≤ M then
            π * I * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ) * P (j - 1) x else 0) =
          ∑ j ∈ Finset.range M,
            z ^ j * P j x * (π * I * z * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ)) := by
        rw [Finset.sum_range_succ']
        simp only [lt_self_iff_false, false_and, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hcond : 0 < j + 1 ∧ j + 1 ≤ M := ⟨Nat.succ_pos j, hj⟩
        simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        ring
      have hsum_add : (∑ j ∈ Finset.range (M + 1), z ^ j * P' j x) =
          (∑ j ∈ Finset.range (M + 1), z ^ j * (if j < M then fderiv ℝ (P j) x w else 0)) +
          (∑ j ∈ Finset.range (M + 1), z ^ j * (if 0 < j ∧ j ≤ M then
            π * I * (((2 : ℝ) * inner ℝ x w : ℝ) : ℂ) * P (j - 1) x else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [P', mul_add]
      rw [hsum_add, hA, hB]
    rw [hsum_split, add_mul, Finset.sum_mul, Finset.sum_mul, add_comm]
    dsimp only [g]
    rw [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring

/-- The `q`-th Fréchet derivative of `y ↦ cexp (π i z ‖y‖^2)` is entire in `z : ℂ`. -/
private lemma differentiable_iteratedFDeriv_gaussian (q : ℕ) (x : E8) (v : Fin q → E8) :
    Differentiable ℂ (fun z : ℂ =>
      iteratedFDeriv ℝ q (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v) := by
  obtain ⟨M, P, _, hP⟩ := exists_poly_rep_iteratedFDeriv_gaussian q v
  have heq : (fun z : ℂ =>
      iteratedFDeriv ℝ q (fun y : E8 => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v) =
      fun z => (∑ j ∈ Finset.range M, z ^ j * P j x) *
        cexp (π * I * z * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    ext z; exact hP z x
  rw [heq]
  refine Differentiable.mul ?_ ?_
  · exact Differentiable.fun_sum fun j _ => (differentiable_id.pow j).mul (differentiable_const _)
  · exact ((differentiable_const _).mul differentiable_id |>.mul (differentiable_const _)).cexp

/-- Complex differentiability in `τ : ℍ` of `iteratedFDeriv ℝ q (gaussianComplexSchwartz τ) x v`. -/
private lemma differentiableAt_iteratedFDeriv_gaussianComplex (q : ℕ) (x : E8) (v : Fin q → E8)
    (τ : ℍ) :
    DifferentiableAt ℂ (fun w : ℂ =>
      iteratedFDeriv ℝ q (gaussianComplexSchwartz (ofComplex w)) x v) (τ : ℂ) := by
  have hd := (differentiable_iteratedFDeriv_gaussian q x v) (τ : ℂ)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
  have hof : ((ofComplex w : ℍ) : ℂ) = w := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  have hfun : (gaussianComplexSchwartz (ofComplex w) : E8 → ℂ) =
      fun y : E8 => cexp (π * I * w * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y; simp [gaussianComplexSchwartz_apply, hof]
  rw [hfun]

private lemma seminorm_smul_complex (p q : ℕ) (c : ℂ) (g : 𝓢(E8, ℂ)) :
    SchwartzMap.seminorm ℝ p q (c • g) = ‖c‖ * SchwartzMap.seminorm ℝ p q g := by
  rw [seminorm_real_eq_complex, seminorm_real_eq_complex, map_smul_eq_mul]

private lemma iteratedFDeriv_schwartz_add (q : ℕ) (f₁ f₂ : 𝓢(E8, ℂ)) (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
      iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := by
  change iteratedFDeriv ℝ q ((f₁ : E8 → ℂ) + (f₂ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_add (f₁.smooth q) (f₂.smooth q)]; rfl

private lemma iteratedFDeriv_schwartz_sub (q : ℕ) (f₁ f₂ : 𝓢(E8, ℂ)) (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (f₁ - f₂ : 𝓢(E8, ℂ)) x v =
      iteratedFDeriv ℝ q f₁ x v - iteratedFDeriv ℝ q f₂ x v := by
  change iteratedFDeriv ℝ q ((f₁ : E8 → ℂ) - (f₂ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_sub (f₁.smooth q) (f₂.smooth q)]; rfl

private lemma iteratedFDeriv_schwartz_neg (q : ℕ) (f₁ : 𝓢(E8, ℂ)) (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (-f₁ : 𝓢(E8, ℂ)) x v = -iteratedFDeriv ℝ q f₁ x v := by
  change iteratedFDeriv ℝ q (-(f₁ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_neg]; rfl

private lemma iteratedFDeriv_schwartz_smul (q : ℕ) (a : ℂ) (f₁ : 𝓢(E8, ℂ)) (x : E8)
    (v : Fin q → E8) :
    iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := by
  change iteratedFDeriv ℝ q (a • (f₁ : E8 → ℂ)) x v = _
  rw [iteratedFDeriv_const_smul_apply (f₁.smooth q).contDiffAt]; rfl

private lemma qmp_add_one_Ioc_Icc :
    MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => x + 1)
      (volume.restrict (Set.Ioc (-1) 0)) (volume.restrict (Set.Icc (-1) 1)) := by
  have hm : Measurable (fun x : ℝ => x + 1) := measurable_id.add_const 1
  refine ⟨hm.aemeasurable, ?_⟩
  have hmap : Measure.map (fun x : ℝ => x + 1) volume = volume :=
    MeasureTheory.map_add_right_eq_self volume 1
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE)]
  rw [Measure.restrict_apply hE] at hE0
  have hsub : (fun x : ℝ => x + 1) ⁻¹' E ∩ Set.Ioc (-1 : ℝ) 0 ⊆
      (fun x : ℝ => x + 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1) := fun x ⟨hxE, hx⟩ =>
    ⟨hxE, by linarith [hx.1], by linarith [hx.2]⟩
  refine le_antisymm ?_ bot_le
  calc volume ((fun x : ℝ => x + 1) ⁻¹' E ∩ Set.Ioc (-1 : ℝ) 0)
      ≤ volume ((fun x : ℝ => x + 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1)) := measure_mono hsub
    _ = Measure.map (fun x : ℝ => x + 1) volume (E ∩ Set.Icc (-1 : ℝ) 1) :=
        (Measure.map_apply hm (hE.inter measurableSet_Icc)).symm
    _ = 0 := by rw [hmap, hE0]

private lemma qmp_sub_one_Ioc_Icc :
    MeasureTheory.QuasiMeasurePreserving (fun x : ℝ => x - 1)
      (volume.restrict (Set.Ioc 0 1)) (volume.restrict (Set.Icc (-1) 1)) := by
  have hm : Measurable (fun x : ℝ => x - 1) := measurable_id.sub_const 1
  refine ⟨hm.aemeasurable, ?_⟩
  have hmap : Measure.map (fun x : ℝ => x - 1) volume = volume := by
    simpa [sub_eq_add_neg] using MeasureTheory.map_add_right_eq_self volume (-1 : ℝ)
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  rw [Measure.map_apply hm hE, Measure.restrict_apply (hm hE)]
  rw [Measure.restrict_apply hE] at hE0
  have hsub : (fun x : ℝ => x - 1) ⁻¹' E ∩ Set.Ioc (0 : ℝ) 1 ⊆
      (fun x : ℝ => x - 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1) := fun x ⟨hxE, hx⟩ =>
    ⟨hxE, by linarith [hx.1], by linarith [hx.2]⟩
  refine le_antisymm ?_ bot_le
  calc volume ((fun x : ℝ => x - 1) ⁻¹' E ∩ Set.Ioc (0 : ℝ) 1)
      ≤ volume ((fun x : ℝ => x - 1) ⁻¹' (E ∩ Set.Icc (-1 : ℝ) 1)) := measure_mono hsub
    _ = Measure.map (fun x : ℝ => x - 1) volume (E ∩ Set.Icc (-1 : ℝ) 1) :=
        (Measure.map_apply hm (hE.inter measurableSet_Icc)).symm
    _ = 0 := by rw [hmap, hE0]

private lemma inv_detour_props {Y : ℝ} (hY : 0 < Y) (Ytop c : ℝ) (z : ℂ)
    (hre : |z.re| ≤ 1 / 3) (hz1 : Y⁻¹ ≤ z.im) (hz2 : z.im ≤ Ytop) :
    Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2) ≤ ((c : ℂ) - z⁻¹).im ∧
      ‖(c : ℂ) - z⁻¹‖ ≤ |c| + Y ∧ ‖(z ^ 4)⁻¹‖ ≤ Y ^ 4 := by
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hz_im : 0 < z.im := hYinv.trans_le hz1
  have hz_norm_ge : Y⁻¹ ≤ ‖z‖ :=
    hz1.trans ((abs_of_pos hz_im).symm.trans_le (Complex.abs_im_le_norm z))
  have hz_nsq_le : Complex.normSq z ≤ (1 / 3 : ℝ) ^ 2 + Ytop ^ 2 := by
    rw [Complex.normSq_apply]
    have hre2 : z.re * z.re ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
    nlinarith
  have hz_nsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun h => by
    rw [h, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  refine ⟨?_, ?_, ?_⟩
  · have him : ((c : ℂ) - z⁻¹).im = z.im / Complex.normSq z := by simp [Complex.inv_im]; ring
    rw [him]
    exact (div_le_div_iff₀ (by positivity) hz_nsq_pos).mpr (by nlinarith)
  · calc ‖(c : ℂ) - z⁻¹‖ ≤ ‖(c : ℂ)‖ + ‖z⁻¹‖ := norm_sub_le _ _
      _ = |c| + ‖z‖⁻¹ := by simp [Complex.norm_real]
      _ ≤ |c| + (Y⁻¹)⁻¹ := by gcongr
      _ = |c| + Y := by simp
  · rw [norm_inv, norm_pow, inv_le_iff_one_le_mul₀ (pow_pos (hYinv.trans_le hz_norm_ge) 4)]
    have h1 : 1 = (Y * Y⁻¹) ^ 4 := by rw [mul_inv_cancel₀ hY.ne', one_pow]
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hYinv.le hz_norm_ge 4) (by positivity)

/-- Quantitative Schwartz-space constructor for a compact-interval Gaussian integral
`x ↦ ∫ t in a..b, w t * cexp (π i (γ t) ‖x‖^2)`. -/
private lemma exists_schwartzMap_seg {a b lam Mγ C : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hC : 0 ≤ C) {w γ : ℝ → ℂ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Ioc a b)))
    (hw_bd : ∀ t ∈ Set.Ioc a b, ‖w t‖ ≤ C)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc a b)))
    (hγ_im : ∀ t ∈ Set.Ioc a b, lam ≤ (γ t).im)
    (hγ_norm : ∀ t ∈ Set.Ioc a b, ‖γ t‖ ≤ Mγ) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ t in a..b, w t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ q x, iteratedFDeriv ℝ q f x = ∫ t in Set.Ioc a b,
        w t • iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x) ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * lam) * (b - a) * C * Real.exp (π * lam) *
          (1 + π * Mγ) ^ q) := by
  by_cases hlt : a < b
  swap
  · have hba : b = a := le_antisymm (not_lt.mp hlt) hab
    subst hba
    refine ⟨0, fun x => by simp, fun _ _ _ => rfl, fun q x => by
      simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure]; ext v; simp,
      fun p q => by simp⟩
  have hMγ0 : 0 ≤ Mγ := (norm_nonneg (γ b)).trans (hγ_norm b ⟨hlt, le_rfl⟩)
  have hlam_pos : 0 < π * lam := mul_pos Real.pi_pos hlam
  let wt : ℝ → ℝ := fun _ => C * Real.exp (π * lam)
  obtain ⟨f, hfx, hfrad, hfd, hfsem⟩ :=
    exists_schwartzMap_gaussianIntegral_quant 8 (w := wt) measurableSet_Ioc hw_meas hγ_meas
      (fun t ht => lt_of_lt_of_le hlam (hγ_im t ht))
      (fun p q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * (1 + π * Mγ) ^ p * (1 + lam⁻¹ ^ q))).mono' ?_ ?_
        · exact ((hw_meas.norm.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow p)).mul
            (aestronglyMeasurable_const.add
              (((Complex.continuous_im.comp_aestronglyMeasurable
                hγ_meas).aemeasurable.inv.pow_const q).aestronglyMeasurable)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have him : 0 < (γ t).im := lt_of_lt_of_le hlam (hγ_im t ht)
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 := hw_bd t ht
          have h2 : (1 + π * ‖γ t‖) ^ p ≤ (1 + π * Mγ) ^ p :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) p
          have h3 : (γ t).im⁻¹ ^ q ≤ lam⁻¹ ^ q :=
            pow_le_pow_left₀ (inv_nonneg.mpr him.le) (inv_anti₀ hlam (hγ_im t ht)) q
          gcongr)
      hlam_pos
      (fun q => by
        refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := C * Real.exp (π * lam) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
        · exact aestronglyMeasurable_const.mul
            ((aestronglyMeasurable_const.add
              (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hwt0 : 0 ≤ wt t := by simp only [wt]; positivity
          rw [Real.norm_of_nonneg (by positivity)]
          have h2 : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) q
          simp only [wt]; gcongr)
      (fun t ht r _ => by
        have hsq : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
        have h1 : -π * (γ t).im * r ^ 2 ≤ -π * lam * r ^ 2 := by
          have : π * lam * r ^ 2 ≤ π * (γ t).im * r ^ 2 := by
            have := mul_le_mul_of_nonneg_left (hγ_im t ht) Real.pi_pos.le
            exact mul_le_mul_of_nonneg_right this (sq_nonneg r)
          linarith
        have hexp : Real.exp (-π * (γ t).im * r ^ 2) ≤
            Real.exp (π * lam) * Real.exp (-(π * lam) * r) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hlam_pos, hsq, h1])
        calc ‖w t‖ * Real.exp (-π * (γ t).im * r ^ 2)
            ≤ C * (Real.exp (π * lam) * Real.exp (-(π * lam) * r)) :=
              mul_le_mul (hw_bd t ht) hexp (Real.exp_pos _).le hC
          _ = wt t * Real.exp (-(π * lam) * r) := by simp only [wt]; ring)
  refine ⟨f, fun x => by rw [intervalIntegral.integral_of_le hab, hfx x], hfrad, hfd, fun p q => ?_⟩
  have hle_int : (∫ t in Set.Ioc a b, wt t * (1 + π * ‖γ t‖) ^ q) ≤
      (b - a) * (C * Real.exp (π * lam) * (1 + π * Mγ) ^ q) := by
    have hint1 : IntegrableOn (fun t => wt t * (1 + π * ‖γ t‖) ^ q) (Set.Ioc a b) volume := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := C * Real.exp (π * lam) * (1 + π * Mγ) ^ q)).mono' ?_ ?_
      · exact aestronglyMeasurable_const.mul
          ((aestronglyMeasurable_const.add
            (aestronglyMeasurable_const.mul hγ_meas.norm)).pow q)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hwt0 : 0 ≤ wt t := by simp only [wt]; positivity
        rw [Real.norm_of_nonneg (by positivity)]
        have h1 : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * Mγ) ^ q :=
          pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) q
        simp only [wt]; gcongr
    calc ∫ t in Set.Ioc a b, wt t * (1 + π * ‖γ t‖) ^ q
        ≤ ∫ _ in Set.Ioc a b, C * Real.exp (π * lam) * (1 + π * Mγ) ^ q := by
          refine setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun t ht => ?_
          have h1 : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * Mγ) ^ q :=
            pow_le_pow_left₀ (by positivity) (by gcongr; exact hγ_norm t ht) q
          simp only [wt]; gcongr
      _ = (b - a) * (C * Real.exp (π * lam) * (1 + π * Mγ) ^ q) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
  have hconst := schwartzGaussianConst_pos 8 p q hlam_pos
  calc SchwartzMap.seminorm ℝ p q f
      ≤ schwartzGaussianConst 8 p q (π * lam) *
          ∫ t in Set.Ioc a b, wt t * (1 + π * ‖γ t‖) ^ q := hfsem p q
    _ ≤ schwartzGaussianConst 8 p q (π * lam) *
          ((b - a) * (C * Real.exp (π * lam) * (1 + π * Mγ) ^ q)) := by gcongr
    _ = schwartzGaussianConst 8 p q (π * lam) * (b - a) * C * Real.exp (π * lam) *
          (1 + π * Mγ) ^ q := by ring

/-- The seminorm constant of `exists_schwartzMap_vertDetourPiece` (it depends only on `Y`, `Ytop`
and the shift `c`, not on the kernel). -/
private def vertDetourK (Y Ytop c : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  schwartzGaussianConst 8 p q (π * (Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2))) * (2 / 3 + (Ytop - Y⁻¹)) *
      Y ^ 4 * Real.exp (π * (Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2))) * (1 + π * (|c| + Y)) ^ q +
    schwartzGaussianConst 8 p q π *
      (∫ u in Set.Ioi Ytop, Ytop⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Ytop⁻¹)) ^ q)

/-- The seminorm constant of `exists_schwartzMap_TrectDetourVert` (kernel-independent). -/
private def trectDetourVertK (Y Ytop : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  (1 / 2 : ℝ) * (vertDetourK Y Ytop (-1) p q + vertDetourK Y Ytop 1 p q +
    2 * vertDetourK Y Ytop 0 p q +
    2 * schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
    2 * schwartzGaussianConst 8 p q (π * Y) *
      (∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q))

/-- Pointwise rectangular contour operator with left-detoured vertical ray `TvertDetourVal`. -/
private def TrectDetourVertVal (s : Sector) (Y Ytop : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * TvertDetourVal s Y Ytop φ r2 +
      ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupVal Y φ r2)

/-- Pointwise rectangular contour operator with both `Tvert` and `Tup` left-detoured. -/
private def TrectDetourBothVal (s : Sector) (Y Ytop : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2) * TvertDetourVal s Y Ytop φ r2 +
      ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupDetourVal Y Ytop φ r2)

/-- The segment part of `vertDetourK`. -/
private def vertDetourSegK (Y Ytop c : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  schwartzGaussianConst 8 p q (π * (Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2))) * (2 / 3 + (Ytop - Y⁻¹)) *
    Y ^ 4 * Real.exp (π * (Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2))) * (1 + π * (|c| + Y)) ^ q

/-- The ray part of `vertDetourK`. -/
private def vertDetourTailK (Ytop c : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  schwartzGaussianConst 8 p q π *
    (∫ u in Set.Ioi Ytop, Ytop⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Ytop⁻¹)) ^ q)

private lemma vertDetourK_eq (Y Ytop c : ℝ) (p q : ℕ) :
    vertDetourK Y Ytop c p q = vertDetourSegK Y Ytop c p q + vertDetourTailK Ytop c p q := rfl

/-- Quantitative Schwartz-space constructor for the detoured vertical piece `TvertDetourVal`
shifted by real `c` (i.e. multiplying by `cexp (π i c ‖x‖^2)`), with separate constants `C` for
the three segments and `Ct` for the vertical ray above `Ytop`. -/
private lemma exists_schwartzMap_vertDetourPiece_two (s : Sector) {Y Ytop C Ct : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) (hCt : 0 ≤ Ct) (c : ℝ) {φ : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
        TvertDetourVal s Y Ytop φ (‖x‖ ^ 2)) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        vertDetourSegK Y Ytop c p q * C + vertDetourTailK Ytop c p q * Ct) := by
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hYtop0 : 0 < Ytop := hYinv.trans hYtop
  have hsign1 : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  let lam_v : ℝ := Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2)
  have hlam_v : 0 < lam_v := by positivity
  let M_v : ℝ := |c| + Y
  have hM_v : 0 ≤ M_v := by positivity
  -- Bottom segment `x ∈ [-1/3, 0]`, `w = x + Y⁻¹ * I`
  obtain ⟨f_bot, hbot_eq, hbot_rad, _, hbot_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := M_v) (C := Y ^ 4 * C)
    (by norm_num) hlam_v (by positivity)
    (w := fun x : ℝ =>
      -s.sign * (((x : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ * φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
    (γ := fun x : ℝ => (c : ℂ) - ((x : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
    (by
      have hcont : Continuous (fun x : ℝ => -s.sign * (((x : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹) := by
        refine continuous_const.mul (Continuous.inv₀
          ((Complex.continuous_ofReal.add continuous_const).pow 4) fun x => pow_ne_zero 4 ?_)
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact hcont.aestronglyMeasurable.mul hbot_meas)
    (fun x hx => by
      have hp := inv_detour_props hY Ytop c ((x : ℂ) + (Y⁻¹ : ℂ) * I)
        (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by simp)
        (by simpa using hYtop.le)
      rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
      exact mul_le_mul hp.2.2 (hbot_bd x hx) (norm_nonneg _) (by positivity))
    (by
      refine (continuous_const.sub (Continuous.inv₀
        (Complex.continuous_ofReal.add continuous_const) fun x => ?_)).aestronglyMeasurable
      intro h; have := congrArg Complex.im h; simp at this; linarith)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Y⁻¹ : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp) (by simpa using hYtop.le)).1)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Y⁻¹ : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simp) (by simpa using hYtop.le)).2.1)
  -- Left vertical segment `y ∈ [Y⁻¹, Ytop]`, `w = -1/3 + y * I`
  obtain ⟨f_left, hleft_eq, hleft_rad, _, hleft_sem⟩ := exists_schwartzMap_seg
    (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := M_v) (C := Y ^ 4 * C)
    hYtop.le hlam_v (by positivity)
    (w := fun y : ℝ =>
      -s.sign * (((-1 / 3 : ℂ) + (y : ℂ) * I) ^ 4)⁻¹ * φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
    (γ := fun y : ℝ => (c : ℂ) - ((-1 / 3 : ℂ) + (y : ℂ) * I)⁻¹)
    (by
      have hcont : Continuous (fun y : ℝ => -s.sign * (((-1 / 3 : ℂ) + (y : ℂ) * I) ^ 4)⁻¹) := by
        refine continuous_const.mul (Continuous.inv₀
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
          fun y => pow_ne_zero 4 ?_)
        intro h; have := congrArg Complex.re h; norm_num at this
      exact hcont.aestronglyMeasurable.mul hleft_meas)
    (fun y hy => by
      have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (y : ℂ) * I)
        (by simp; norm_num) (by simpa using hy.1.le) (by simpa using hy.2)
      rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
      exact mul_le_mul hp.2.2 (hleft_bd y hy) (norm_nonneg _) (by positivity))
    (by
      refine (continuous_const.sub (Continuous.inv₀
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y => ?_))
        |>.aestronglyMeasurable
      intro h; have := congrArg Complex.re h; norm_num at this)
    (fun y hy => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (y : ℂ) * I)
      (by simp; norm_num) (by simpa using hy.1.le) (by simpa using hy.2)).1)
    (fun y hy => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (y : ℂ) * I)
      (by simp; norm_num) (by simpa using hy.1.le) (by simpa using hy.2)).2.1)
  -- Top segment `x ∈ [-1/3, 0]`, `w = x + Ytop * I`
  obtain ⟨f_top, htop_eq, htop_rad, _, htop_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := M_v) (C := Y ^ 4 * C)
    (by norm_num) hlam_v (by positivity)
    (w := fun x : ℝ =>
      -s.sign * (((x : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ * φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
    (γ := fun x : ℝ => (c : ℂ) - ((x : ℂ) + (Ytop : ℂ) * I)⁻¹)
    (by
      have hcont : Continuous (fun x : ℝ => -s.sign * (((x : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹) := by
        refine continuous_const.mul (Continuous.inv₀
          ((Complex.continuous_ofReal.add continuous_const).pow 4) fun x => pow_ne_zero 4 ?_)
        intro h; have := congrArg Complex.im h; simp at this; linarith
      exact hcont.aestronglyMeasurable.mul htop_meas)
    (fun x hx => by
      have hp := inv_detour_props hY Ytop c ((x : ℂ) + (Ytop : ℂ) * I)
        (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by simpa using hYtop.le)
        (by simp)
      rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
      exact mul_le_mul hp.2.2 (htop_bd x hx) (norm_nonneg _) (by positivity))
    (by
      refine (continuous_const.sub (Continuous.inv₀
        (Complex.continuous_ofReal.add continuous_const) fun x => ?_)).aestronglyMeasurable
      intro h; have := congrArg Complex.im h; simp at this; linarith)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Ytop : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simpa using hYtop.le) (by simp)).1)
    (fun x hx => (inv_detour_props hY Ytop c ((x : ℂ) + (Ytop : ℂ) * I)
      (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simpa using hYtop.le) (by simp)).2.1)
  -- Upper vertical ray `u ∈ (Ytop, ∞)`
  obtain ⟨f_ray, hray_eq, hray_rad, _, hray_sem⟩ :=
    exists_schwartzMap_vertPiece hYtop0 hCt c hray_meas hray_bd
  let f : 𝓢(E8, ℂ) := -f_bot + (I : ℂ) • f_left + f_top + (-s.sign * I) • f_ray
  refine ⟨f, fun x => ?_, ?_, fun p q => ?_⟩
  · simp only [f, add_apply, neg_apply, smul_apply, smul_eq_mul, hbot_eq, hleft_eq, htop_eq,
      hray_eq, TvertDetourVal]
    have hpull_seg : ∀ (a b : ℝ) (g : ℝ → ℂ) (γ : ℝ → ℂ),
        cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          (∫ t in a..b, g t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
          ∫ t in a..b, g t * cexp (π * I * ((c : ℂ) + γ t) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      intro a b g γ
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have he : cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * ((c : ℂ) + γ t) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← he]; ring
    have hpull_ray : cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
        (∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
        ∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hYtop0.trans hu).ne'
      have he : cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) =
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        field_simp [huC]; ring_nf; rw [Complex.I_sq]; ring
      rw [← he]; ring
    have hb := hpull_seg (-1 / 3) 0
      (fun t => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
        φ (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
      (fun t => -((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
    have hl := hpull_seg Y⁻¹ Ytop
      (fun t => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
        φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
      (fun t => -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
    have ht := hpull_seg (-1 / 3) 0
      (fun t => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
        φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
      (fun t => -((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
    simp only [← sub_eq_add_neg] at hb hl ht
    rw [mul_add, mul_add, mul_add, mul_neg, hb, mul_left_comm _ I, hl, ht,
      mul_left_comm _ (-s.sign * I), hpull_ray]
  · intro x y hxy
    simp only [f, add_apply, neg_apply, smul_apply, hbot_rad x y hxy, hleft_rad x y hxy,
      htop_rad x y hxy, hray_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        SchwartzMap.seminorm ℝ p q f_bot + SchwartzMap.seminorm ℝ p q f_left +
        SchwartzMap.seminorm ℝ p q f_top + SchwartzMap.seminorm ℝ p q f_ray := by
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        (-f_bot + (I : ℂ) • f_left + f_top) ((-s.sign * I) • f_ray)
      have h2 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot + (I : ℂ) • f_left) f_top
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot) ((I : ℂ) • f_left)
      have hneg : SchwartzMap.seminorm ℝ p q (-f_bot) = SchwartzMap.seminorm ℝ p q f_bot :=
        map_neg_eq_map _ _
      have hI : SchwartzMap.seminorm ℝ p q ((I : ℂ) • f_left) =
          SchwartzMap.seminorm ℝ p q f_left := by
        rw [seminorm_smul_complex, Complex.norm_I, one_mul]
      have hsI : SchwartzMap.seminorm ℝ p q ((-s.sign * I) • f_ray) =
          SchwartzMap.seminorm ℝ p q f_ray := by
        rw [seminorm_smul_complex, norm_mul, norm_neg, hsign1, Complex.norm_I, mul_one, one_mul]
      linarith
    have hbot' := hbot_sem p q
    have hleft' := hleft_sem p q
    have htop' := htop_sem p q
    have hray' := hray_sem p q
    have h0sub : (0 : ℝ) - -1 / 3 = 1 / 3 := by norm_num
    rw [h0sub] at hbot' htop'
    simp only [lam_v, M_v] at hbot' hleft' htop'
    dsimp only [vertDetourSegK, vertDetourTailK]
    linarith

/-- Quantitative Schwartz-space constructor for the detoured vertical piece `TvertDetourVal`
shifted by real `c` (i.e. multiplying by `cexp (π i c ‖x‖^2)`). -/
private lemma exists_schwartzMap_vertDetourPiece (s : Sector) {Y Ytop C : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) (c : ℝ) {φ : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) :
    ∃ K : ℕ → ℕ → ℝ, K = vertDetourK Y Ytop c ∧ (∀ p q, 0 ≤ K p q) ∧
      ∃ f : 𝓢(E8, ℂ),
        (∀ x, f x = cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          TvertDetourVal s Y Ytop φ (‖x‖ ^ 2)) ∧
        Radial f ∧
        (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ K p q * C) := by
  obtain ⟨f, hf, hrad, hsem⟩ := exists_schwartzMap_vertDetourPiece_two s hY hYtop hC hC c
    hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hray_meas hray_bd
  refine ⟨_, rfl, fun p q => ?_, f, hf, hrad, fun p q => ?_⟩
  · have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
    have hYtop0 : 0 < Ytop := hYinv.trans hYtop
    have hpos1 := schwartzGaussianConst_pos 8 p q
      (mul_pos Real.pi_pos (show 0 < Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2) by positivity))
    have hpos2 := schwartzGaussianConst_pos 8 p q Real.pi_pos
    have hint_nn : 0 ≤ ∫ u in Set.Ioi Ytop,
        Ytop⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (|c| + Ytop⁻¹)) ^ q :=
      setIntegral_nonneg measurableSet_Ioi fun u _ => by positivity
    have h1 : 0 ≤ 2 / 3 + (Ytop - Y⁻¹) := by linarith
    rw [vertDetourK_eq]; dsimp only [vertDetourSegK, vertDetourTailK]
    positivity
  · rw [vertDetourK_eq, add_mul]; exact hsem p q

/-- The segment part of the seminorm constant of `TupDetourVal`. -/
private def upDetourSegK (Y Ytop : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  2 * schwartzGaussianConst 8 p q (π * Y) * (2 / 3 + (Ytop - Y)) * Real.exp (π * Y) *
    (1 + π * (1 / 3 + Ytop)) ^ q

/-- The ray part of the seminorm constant of `TupDetourVal`. -/
private def upDetourTailK (Ytop : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  2 * schwartzGaussianConst 8 p q (π * Ytop) *
    (∫ t in Set.Ioi Ytop, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q)

/-- Quantitative Schwartz-space constructor for the detoured upper piece `TupDetourVal`, with
separate constants `C` for the segments and `Ct` for the ray above `Ytop`. -/
private lemma exists_schwartzMap_upDetourPiece_two {Y Ytop C Ct : ℝ}
    (hY : 0 < Y) (hYtop : Y < Ytop) (hC : 0 ≤ C) (hCt : 0 ≤ Ct) {φ : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y Ytop, ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun t : ℝ => φ (ofComplex (I * (t : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ Ct * Real.exp (-π * t)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = TupDetourVal Y Ytop φ (‖x‖ ^ 2)) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ upDetourSegK Y Ytop p q * C +
        upDetourTailK Ytop p q * Ct) := by
  have hYtop0 : 0 < Ytop := hY.trans hYtop
  let M_u : ℝ := 1 / 3 + Ytop
  have hM_u : 0 ≤ M_u := by positivity
  have hnorm_le : ∀ w : ℂ, |w.re| ≤ 1 / 3 → 0 ≤ w.im → w.im ≤ Ytop → ‖w‖ ≤ M_u := by
    intro w hre hw1 hw2
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ = |w.re| + w.im := by rw [abs_of_nonneg hw1]
      _ ≤ 1 / 3 + Ytop := by linarith
  obtain ⟨f_bot, hbot_eq, hbot_rad, _, hbot_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := Y) (Mγ := M_u) (C := C) (by norm_num) hY hC
    (w := fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
    (γ := fun x : ℝ => (x : ℂ) + (Y : ℂ) * I)
    hbot_meas hbot_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp)
    (fun x hx => hnorm_le _ (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simpa using hY.le) (by simpa using hYtop.le))
  obtain ⟨f_left, hleft_eq, hleft_rad, _, hleft_sem⟩ := exists_schwartzMap_seg
    (a := Y) (b := Ytop) (lam := Y) (Mγ := M_u) (C := C) hYtop.le hY hC
    (w := fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
    (γ := fun y : ℝ => (-1 / 3 : ℂ) + (y : ℂ) * I)
    hleft_meas hleft_bd
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
    (fun y hy => by simpa using hy.1.le)
    (fun y hy => hnorm_le _ (by simp; norm_num) (by simpa using (hY.trans hy.1).le)
      (by simpa using hy.2))
  obtain ⟨f_top, htop_eq, htop_rad, _, htop_sem⟩ := exists_schwartzMap_seg
    (a := -1 / 3) (b := 0) (lam := Y) (Mγ := M_u) (C := C) (by norm_num) hY hC
    (w := fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
    (γ := fun x : ℝ => (x : ℂ) + (Ytop : ℂ) * I)
    htop_meas htop_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simpa using hYtop.le)
    (fun x hx => hnorm_le _ (by simp [abs_le]; constructor <;> linarith [hx.1, hx.2])
      (by simpa using hYtop0.le) (by simp))
  obtain ⟨f_ray, hray_eq, hray_rad, _, hray_sem⟩ :=
    exists_schwartzMap_upPiece hYtop0 hCt hray_meas hray_bd
  let f : 𝓢(E8, ℂ) := (2 : ℂ) • (-f_bot + (I : ℂ) • f_left + f_top) + (2 * I : ℂ) • f_ray
  refine ⟨f, fun x => ?_, ?_, fun p q => ?_⟩
  · simp only [f, add_apply, neg_apply, smul_apply, smul_eq_mul, hbot_eq, hleft_eq, htop_eq,
      hray_eq, TupDetourVal]
  · intro x y hxy
    simp only [f, add_apply, neg_apply, smul_apply, hbot_rad x y hxy, hleft_rad x y hxy,
      htop_rad x y hxy, hray_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        2 * (SchwartzMap.seminorm ℝ p q f_bot + SchwartzMap.seminorm ℝ p q f_left +
          SchwartzMap.seminorm ℝ p q f_top) + 2 * SchwartzMap.seminorm ℝ p q f_ray := by
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        ((2 : ℂ) • (-f_bot + (I : ℂ) • f_left + f_top)) ((2 * I : ℂ) • f_ray)
      have h2 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot + (I : ℂ) • f_left) f_top
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (-f_bot) ((I : ℂ) • f_left)
      have h2s : SchwartzMap.seminorm ℝ p q ((2 : ℂ) • (-f_bot + (I : ℂ) • f_left + f_top)) =
          2 * SchwartzMap.seminorm ℝ p q (-f_bot + (I : ℂ) • f_left + f_top) := by
        rw [seminorm_smul_complex]; norm_num
      have h2I : SchwartzMap.seminorm ℝ p q ((2 * I : ℂ) • f_ray) =
          2 * SchwartzMap.seminorm ℝ p q f_ray := by
        rw [seminorm_smul_complex, norm_mul, Complex.norm_I, mul_one]; norm_num
      have hneg : SchwartzMap.seminorm ℝ p q (-f_bot) = SchwartzMap.seminorm ℝ p q f_bot :=
        map_neg_eq_map _ _
      have hI : SchwartzMap.seminorm ℝ p q ((I : ℂ) • f_left) =
          SchwartzMap.seminorm ℝ p q f_left := by
        rw [seminorm_smul_complex, Complex.norm_I, one_mul]
      linarith
    have hbot' := hbot_sem p q
    have hleft' := hleft_sem p q
    have htop' := htop_sem p q
    have hray' := hray_sem p q
    have h0sub : (0 : ℝ) - -1 / 3 = 1 / 3 := by norm_num
    rw [h0sub] at hbot' htop'
    simp only [M_u] at hbot' hleft' htop'
    dsimp only [upDetourSegK, upDetourTailK]
    linarith

/-- Quantitative Schwartz-space constructor for the detoured upper piece `TupDetourVal`. -/
private lemma exists_schwartzMap_upDetourPiece {Y Ytop C : ℝ}
    (hY : 0 < Y) (hYtop : Y < Ytop) (hC : 0 ≤ C) {φ : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y Ytop, ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun t : ℝ => φ (ofComplex (I * (t : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C * Real.exp (-π * t)) :
    ∃ K : ℕ → ℕ → ℝ, (∀ p q, 0 ≤ K p q) ∧
      ∃ f : 𝓢(E8, ℂ),
        (∀ x, f x = TupDetourVal Y Ytop φ (‖x‖ ^ 2)) ∧
        Radial f ∧
        (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ K p q * C) := by
  obtain ⟨f, hf, hrad, hsem⟩ := exists_schwartzMap_upDetourPiece_two hY hYtop hC hC
    hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hray_meas hray_bd
  refine ⟨fun p q => upDetourSegK Y Ytop p q + upDetourTailK Ytop p q, fun p q => ?_, f, hf,
    hrad, fun p q => by rw [add_mul]; exact hsem p q⟩
  have hYtop0 : 0 < Ytop := hY.trans hYtop
  have h1 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hY)
  have h2 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hYtop0)
  have hint_nn : 0 ≤ ∫ t in Set.Ioi Ytop, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have ht0 : 0 ≤ t := (hYtop0.trans ht).le; positivity
  have h3 : 0 ≤ 2 / 3 + (Ytop - Y) := by linarith
  dsimp only [upDetourSegK, upDetourTailK]
  positivity

/-- Quantitative Schwartz-space constructor for `TrectDetourVertVal`. -/
private lemma exists_schwartzMap_TrectDetourVert (s : Sector) {Y Ytop C : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) {φ g3 : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (min Ytop Y))))
    (hray_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (min Ytop Y))),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C) :
    ∃ K : ℕ → ℕ → ℝ, K = trectDetourVertK Y Ytop ∧ (∀ p q, 0 ≤ K p q) ∧
      ∃ f : 𝓢(E8, ℂ),
        (∀ x, f x = TrectDetourVertVal s Y Ytop φ g3 (‖x‖ ^ 2)) ∧
        Radial f ∧
        (∀ p q, SchwartzMap.seminorm ℝ p q f ≤ K p q * C) := by
  have hsub_top : Set.Ioi Ytop ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  have hrm_top := hray_meas.mono_set hsub_top
  have hrb_top := ae_restrict_of_ae_restrict_of_subset hsub_top hray_bd
  have hrm_Y := hray_meas.mono_set hsub_Y
  have hrb_Y := ae_restrict_of_ae_restrict_of_subset hsub_Y hray_bd
  obtain ⟨Km, hKmd, hKm, fvm, hfvm_eq, hfvm_rad, hfvm_sem⟩ :=
    exists_schwartzMap_vertDetourPiece s hY hYtop hC (-1)
      hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hrm_top hrb_top
  obtain ⟨Kp, hKpd, hKp, fvp, hfvp_eq, hfvp_rad, hfvp_sem⟩ :=
    exists_schwartzMap_vertDetourPiece s hY hYtop hC 1
      hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hrm_top hrb_top
  obtain ⟨K0, hK0d, hK0, fv0, hfv0_eq, hfv0_rad, hfv0_sem⟩ :=
    exists_schwartzMap_vertDetourPiece s hY hYtop hC 0
      hbot_meas hbot_bd hleft_meas hleft_bd htop_meas htop_bd hrm_top hrb_top
  have hg3_meas_L : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1) 0)) :=
    hg3_meas.comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hg3_meas_R : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc 0 1)) :=
    hg3_meas.comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  obtain ⟨fL, hfL_eq, hfL_rad, _, hfL_sem⟩ := exists_schwartzMap_horPiece
    (a := -1) (b := 0) (by norm_num) hY hC hg3_meas_L
    (fun x hx => hg3_bd (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fR, hfR_eq, hfR_rad, _, hfR_sem⟩ := exists_schwartzMap_horPiece
    (a := 0) (b := 1) (by norm_num) hY hC hg3_meas_R
    (fun x hx => hg3_bd (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fup, hfup_eq, hfup_rad, _, hfup_sem⟩ := exists_schwartzMap_upPiece hY hC hrm_Y hrb_Y
  let f : 𝓢(E8, ℂ) :=
    (1 / 2 : ℂ) • (fvm + fvp - (2 : ℂ) • fv0 + fL - fR + (2 * I : ℂ) • fup)
  let K : ℕ → ℕ → ℝ := fun p q =>
    (1 / 2 : ℝ) * (Km p q + Kp p q + 2 * K0 p q +
      2 * schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
      2 * schwartzGaussianConst 8 p q (π * Y) *
        (∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q))
  subst hKmd hKpd hK0d
  refine ⟨K, rfl, fun p q => ?_, f, fun x => ?_, ?_, fun p q => ?_⟩
  · have h1 := hKm p q; have h2 := hKp p q; have h3 := hK0 p q
    have h4 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hY)
    have h5 : 0 ≤ ∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => by
        have ht0 : 0 ≤ t := (hY.trans ht).le; positivity
    positivity
  · simp only [f, smul_apply, add_apply, sub_apply, smul_eq_mul, hfvm_eq, hfvp_eq, hfv0_eq,
      hfL_eq, hfR_eq, hfup_eq, TrectDetourVertVal, ThorLVal, ThorRVal, TupVal]
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [h0, hm, hp]; ring
  · intro x y hxy
    simp only [f, smul_apply, add_apply, sub_apply, hfvm_rad x y hxy, hfvp_rad x y hxy,
      hfv0_rad x y hxy, hfL_rad x y hxy, hfR_rad x y hxy, hfup_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvm + SchwartzMap.seminorm ℝ p q fvp +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
      rw [seminorm_smul_complex, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      gcongr
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        (fvm + fvp - (2 : ℂ) • fv0 + fL - fR) ((2 * I : ℂ) • fup)
      have h2 := map_sub_le_add (SchwartzMap.seminorm ℝ p q)
        (fvm + fvp - (2 : ℂ) • fv0 + fL) fR
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (fvm + fvp - (2 : ℂ) • fv0) fL
      have h4 := map_sub_le_add (SchwartzMap.seminorm ℝ p q) (fvm + fvp) ((2 : ℂ) • fv0)
      have h5 := map_add_le_add (SchwartzMap.seminorm ℝ p q) fvm fvp
      have h2v : SchwartzMap.seminorm ℝ p q ((2 : ℂ) • fv0) =
          2 * SchwartzMap.seminorm ℝ p q fv0 := by rw [seminorm_smul_complex]; norm_num
      have h2u : SchwartzMap.seminorm ℝ p q ((2 * I : ℂ) • fup) =
          2 * SchwartzMap.seminorm ℝ p q fup := by
        rw [seminorm_smul_complex, norm_mul, Complex.norm_I, mul_one]; norm_num
      linarith
    have hL' := hfL_sem p q; have hR' := hfR_sem p q; have hu' := hfup_sem p q
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
      sub_neg_eq_add, zero_add, sub_zero, mul_one] at hL' hR'
    have hm' := hfvm_sem p q; have hp' := hfvp_sem p q; have h0' := hfv0_sem p q
    dsimp only [K]; linarith

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a vertical-ray
Schwartz piece `w ↦ vertPiece (φ w)`. -/
private lemma differentiableAt_vertPiece_deriv {Y₀ C r : ℝ} (hY₀ : 0 < Y₀) (hC : 0 ≤ C)
    (hr : 0 < r) (c : ℝ) {w₀ : ℂ} {φ : ℂ → ℝ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8, F w x =
      ∫ u in Set.Ioi Y₀, ((u : ℂ) ^ 4)⁻¹ * φ w u *
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    (hφ_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (φ w) (volume.restrict (Set.Ioi Y₀)))
    (hφ_diff : ∀ u ∈ Set.Ioi Y₀, DifferentiableOn ℂ (fun w => φ w u) (Metric.ball w₀ (2 * r)))
    (hφ_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi Y₀, ‖φ w u‖ ≤ C * Real.exp (-π * u))
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  let G : ℝ → ℂ := fun u =>
    iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v
  obtain ⟨d₀, K, _, hK⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let Mv : ℝ := ∏ i, ‖v i‖
  let C_G : ℝ := K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv
  have hG_bd : ∀ u ∈ Set.Ioi Y₀, ‖G u‖ ≤ C_G := by
    intro u hu
    have hu0 : 0 < u := hY₀.trans hu
    have hγ_im : 0 < ((c : ℂ) + I / (u : ℂ)).im := by
      have : ((c : ℂ) + I / (u : ℂ)).im = u⁻¹ := by
        simp [div_eq_mul_inv, Complex.inv_re, Complex.ofReal_re]
        field_simp [hu0.ne']
      rw [this]; exact inv_pos.mpr hu0
    have hγ_norm : ‖(c : ℂ) + I / (u : ℂ)‖ ≤ |c| + Y₀⁻¹ := by
      calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
        _ = |c| + u⁻¹ := by
            simp [Complex.norm_real, Real.norm_of_nonneg hu0.le, one_div]
        _ ≤ |c| + Y₀⁻¹ := by gcongr; exact hu.le
    have h1 := (iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x).le_opNorm v
    have h2 := hK _ hγ_im x
    have hexp1 : Real.exp (-π * ((c : ℂ) + I / (u : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg (mul_pos Real.pi_pos hγ_im).le (sq_nonneg ‖x‖); linarith)
    have hp : (1 + π * ‖(c : ℂ) + I / (u : ℂ)‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
      pow_le_pow_left₀ (by positivity) (by gcongr) q
    have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
      h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]; gcongr))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioi Y₀)) := by
    have hγ_cont : ContinuousOn (fun u : ℝ => (c : ℂ) + I / (u : ℂ)) (Set.Ioi Y₀) :=
      continuousOn_const.add (continuousOn_const.div Complex.continuous_ofReal.continuousOn
        fun u hu => Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
    have hcont := (evalMultilinear v).continuous.comp_continuousOn
      ((continuous_iteratedFDeriv_gaussian 8 q x).comp_continuousOn hγ_cont)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hrepr : ∀ w ∈ Metric.ball w₀ (2 * r),
      iteratedFDeriv ℝ q (F w) x v =
        ∫ u in Set.Ioi Y₀, ((u : ℂ) ^ 4)⁻¹ * φ w u * G u := by
    intro w hw
    let φH : ℍ → ℂ := fun z => φ w z.im
    have hφH_eq : ∀ u ∈ Set.Ioi Y₀, φH (ofComplex (I * (u : ℂ))) = φ w u := fun u hu => by
      have him : 0 < (I * (u : ℂ)).im := by simpa using hY₀.trans hu
      simp [φH, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    obtain ⟨f, hfx, _, hfd, _⟩ := exists_schwartzMap_vertPiece hY₀ hC c (φ := φH)
      ((hφ_meas w hw).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact (hφH_eq u hu).symm))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [hφH_eq u hu]; exact hφ_bd w hw u hu)
    have hFf : F w = f := by
      ext y; rw [hF_eq w hw y, hfx y]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hφH_eq u hu]
    rw [hFf, ← evalMultilinear_apply v, hfd q x]
    have hint_vec : IntegrableOn (fun u : ℝ =>
        (((u : ℂ) ^ 4)⁻¹ * φH (ofComplex (I * (u : ℂ)))) •
          iteratedFDeriv ℝ q (fun y : E8 =>
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
        (Set.Ioi Y₀) volume := by
      have hmeas_u : AEStronglyMeasurable (fun u : ℝ =>
          ((u : ℂ) ^ 4)⁻¹ * φH (ofComplex (I * (u : ℂ)))) (volume.restrict (Set.Ioi Y₀)) := by
        have h1 : ContinuousOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹) (Set.Ioi Y₀) :=
          (Complex.continuous_ofReal.continuousOn.pow 4).inv₀
            fun u hu => pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
        exact (h1.aestronglyMeasurable measurableSet_Ioi).mul
          ((hφ_meas w hw).congr (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact (hφH_eq u hu).symm))
      have hmeas_d : AEStronglyMeasurable (fun u : ℝ =>
          iteratedFDeriv ℝ q (fun y : E8 =>
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
          (volume.restrict (Set.Ioi Y₀)) := by
        have hγ_cont : ContinuousOn (fun u : ℝ => (c : ℂ) + I / (u : ℂ)) (Set.Ioi Y₀) :=
          continuousOn_const.add (continuousOn_const.div Complex.continuous_ofReal.continuousOn
            fun u hu => Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
        exact ((continuous_iteratedFDeriv_gaussian 8 q x).comp_continuousOn hγ_cont)
          |>.aestronglyMeasurable measurableSet_Ioi
      refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y₀).const_mul
        (Y₀⁻¹ ^ 4 * C * (K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q)))).mono'
        (hmeas_u.smul hmeas_d) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hY₀.trans hu
      rw [hφH_eq u hu, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hu0.le]
      have hinv4 : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos hY₀ 4) (pow_le_pow_left₀ hY₀.le hu.le 4)
      have hγ_im : 0 < ((c : ℂ) + I / (u : ℂ)).im := by
        have : ((c : ℂ) + I / (u : ℂ)).im = u⁻¹ := by
          simp [div_eq_mul_inv, Complex.inv_re, Complex.ofReal_re]
          field_simp [hu0.ne']
        rw [this]; exact inv_pos.mpr hu0
      have hγ_norm : ‖(c : ℂ) + I / (u : ℂ)‖ ≤ |c| + Y₀⁻¹ := by
        calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
          _ = |c| + u⁻¹ := by
              simp [Complex.norm_real, Real.norm_of_nonneg hu0.le, one_div]
          _ ≤ |c| + Y₀⁻¹ := by gcongr; exact hu.le
      have h2 := hK _ hγ_im x
      have hexp1 : Real.exp (-π * ((c : ℂ) + I / (u : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (mul_pos Real.pi_pos hγ_im).le (sq_nonneg ‖x‖); linarith)
      have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q) := by
        have hp : (1 + π * ‖(c : ℂ) + I / (u : ℂ)‖) ^ q ≤ (1 + π * (|c| + Y₀⁻¹)) ^ q :=
          pow_le_pow_left₀ (by positivity) (by gcongr) q
        exact h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans
          (by rw [mul_one]; gcongr))
      calc (u ^ 4)⁻¹ * ‖φ w u‖ * ‖iteratedFDeriv ℝ q _ x‖
          ≤ Y₀⁻¹ ^ 4 * (C * Real.exp (-π * u)) *
              (K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q)) := by
            exact mul_le_mul (mul_le_mul hinv4 (hφ_bd w hw u hu) (norm_nonneg _) (by positivity))
              h3 (norm_nonneg _) (by positivity)
        _ = (Y₀⁻¹ ^ 4 * C * (K * (1 + π * (|c| + Y₀⁻¹)) ^ q * (1 + ‖x‖) ^ (d₀ * q))) *
              Real.exp (-π * u) := by ring
    rw [← (evalMultilinear v).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [evalMultilinear_apply, smul_apply, smul_eq_mul, hφH_eq u hu, G]
  have hdiff_int := differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioi hr
    (f := fun w u => ((u : ℂ) ^ 4)⁻¹ * φ w u * G u)
    (B := fun u => (Y₀⁻¹ ^ 4 * C * C_G) * Real.exp (-π * u))
    (fun w hw => by
      have h1 : ContinuousOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹) (Set.Ioi Y₀) :=
        (Complex.continuous_ofReal.continuousOn.pow 4).inv₀
          fun u hu => pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne')
      exact ((h1.aestronglyMeasurable measurableSet_Ioi).mul (hφ_meas w hw)).mul hG_meas)
    (fun u hu => ((differentiableOn_const _).mul (hφ_diff u hu)).mul (differentiableOn_const _))
    ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y₀).const_mul _)
    (fun w hw u hu => by
      have hu0 : 0 < u := hY₀.trans hu
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      have hinv4 : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos hY₀ 4) (pow_le_pow_left₀ hY₀.le hu.le 4)
      calc (u ^ 4)⁻¹ * ‖φ w u‖ * ‖G u‖
          ≤ Y₀⁻¹ ^ 4 * (C * Real.exp (-π * u)) * C_G :=
            mul_le_mul (mul_le_mul hinv4 (hφ_bd w hw u hu) (norm_nonneg _) (by positivity))
              (hG_bd u hu) (norm_nonneg _) (by positivity)
        _ = (Y₀⁻¹ ^ 4 * C * C_G) * Real.exp (-π * u) := by ring)
  exact hdiff_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (by linarith)) hrepr)

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for an upper-ray
Schwartz piece `w ↦ upPiece (φ w)`. -/
private lemma differentiableAt_upPiece_deriv {Y C r : ℝ} (hY : 0 < Y) (hC : 0 ≤ C) (hr : 0 < r)
    {w₀ : ℂ} {φ : ℂ → ℝ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8, F w x =
      ∫ t in Set.Ioi Y, φ w t * cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    (hφ_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (φ w) (volume.restrict (Set.Ioi Y)))
    (hφ_diff : ∀ t ∈ Set.Ioi Y, DifferentiableOn ℂ (fun w => φ w t) (Metric.ball w₀ (2 * r)))
    (hφ_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ t ∈ Set.Ioi Y, ‖φ w t‖ ≤ C * Real.exp (-π * t))
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  let G : ℝ → ℂ := fun t =>
    iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v
  obtain ⟨d₀, K, _, hK⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let Mv : ℝ := ∏ i, ‖v i‖
  have hG_bd : ∀ t ∈ Set.Ioi Y,
      ‖G t‖ ≤ K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv := by
    intro t ht
    have ht0 : 0 < t := hY.trans ht
    have h1 := (iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x).le_opNorm v
    have h2 := hK (I * (t : ℂ)) (by simpa using ht0) x
    have hnorm : ‖I * (t : ℂ)‖ = t := by simp [Real.norm_of_nonneg ht0.le]
    have hexp1 : Real.exp (-π * (I * (t : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : (I * (t : ℂ)).im = t := by simp
        rw [this]
        have := mul_nonneg (mul_pos Real.pi_pos ht0).le (sq_nonneg ‖x‖); linarith)
    rw [hnorm] at h2
    have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
        cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
      h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioi Y)) := by
    have hcont : Continuous G := (evalMultilinear v).continuous.comp
      ((continuous_iteratedFDeriv_gaussian 8 q x).comp
        ((continuous_const (y := I)).mul Complex.continuous_ofReal))
    exact hcont.aestronglyMeasurable
  have hint_poly : IntegrableOn (fun t : ℝ => Real.exp (-π * t) * (1 + π * t) ^ q)
      (Set.Ioi Y) volume := by
    have hle : ∀ t ∈ Set.Ioi Y, ‖Real.exp (-π * t) * (1 + π * t) ^ q‖ ≤
        (2 : ℝ) ^ q * (Real.exp (-π * t) + π ^ q * (t ^ q * Real.exp (-π * t))) := by
      intro t ht
      have ht0 : 0 ≤ t := (hY.trans ht).le
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (1 + π * t) ^ q ≤ (2 : ℝ) ^ q * (1 + (π * t) ^ q) := by
        have hmax : 1 + π * t ≤ 2 * max 1 (π * t) := by
          linarith [le_max_left 1 (π * t), le_max_right 1 (π * t)]
        calc (1 + π * t) ^ q ≤ (2 * max 1 (π * t)) ^ q :=
              pow_le_pow_left₀ (by positivity) hmax q
          _ = (2 : ℝ) ^ q * (max 1 (π * t)) ^ q := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ q * (1 + (π * t) ^ q) := by
              gcongr
              rcases max_choice 1 (π * t) with h | h <;> rw [h]
              · simp only [one_pow, le_add_iff_nonneg_right]; positivity
              · linarith
      calc Real.exp (-π * t) * (1 + π * t) ^ q
          ≤ Real.exp (-π * t) * ((2 : ℝ) ^ q * (1 + (π * t) ^ q)) := by gcongr
        _ = (2 : ℝ) ^ q * (Real.exp (-π * t) + π ^ q * (t ^ q * Real.exp (-π * t))) := by
            rw [mul_pow]; ring
    refine (((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Y).add
      ((integrableOn_pow_mul_exp_neg_Ioi q Real.pi_pos hY.le).const_mul (π ^ q))).const_mul
      ((2 : ℝ) ^ q)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.add (continuous_const.mul continuous_id)).pow q)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hle t ht
  have hrepr : ∀ w ∈ Metric.ball w₀ (2 * r),
      iteratedFDeriv ℝ q (F w) x v = ∫ t in Set.Ioi Y, φ w t * G t := by
    intro w hw
    let φH : ℍ → ℂ := fun z => φ w z.im
    have hφH_eq : ∀ t ∈ Set.Ioi Y, φH (ofComplex (I * (t : ℂ))) = φ w t := fun t ht => by
      have him : 0 < (I * (t : ℂ)).im := by simpa using hY.trans ht
      simp [φH, UpperHalfPlane.ofComplex_apply_of_im_pos him]
    obtain ⟨f, hfx, _, hfd, _⟩ := exists_schwartzMap_upPiece hY hC (φ := φH)
      ((hφ_meas w hw).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hφH_eq t ht).symm))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hφH_eq t ht]; exact hφ_bd w hw t ht)
    have hFf : F w = f := by
      ext y; rw [hF_eq w hw y, hfx y]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hφH_eq t ht]
    rw [hFf, ← evalMultilinear_apply v, hfd q x]
    have hint_vec : IntegrableOn (fun t : ℝ =>
        φH (ofComplex (I * (t : ℂ))) •
          iteratedFDeriv ℝ q (fun y : E8 =>
            cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
        (Set.Ioi Y) volume := by
      refine (hint_poly.const_mul (C * K * (1 + ‖x‖) ^ (d₀ * q))).mono'
        (((hφ_meas w hw).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hφH_eq t ht).symm))
          |>.smul ((continuous_iteratedFDeriv_gaussian 8 q x).comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hY.trans ht
      rw [hφH_eq t ht, norm_smul]
      have h2 := hK (I * (t : ℂ)) (by simpa using ht0) x
      have hnorm : ‖I * (t : ℂ)‖ = t := by simp [Real.norm_of_nonneg ht0.le]
      have hexp1 : Real.exp (-π * (I * (t : ℂ)).im * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : (I * (t : ℂ)).im = t := by simp
          rw [this]
          have := mul_nonneg (mul_pos Real.pi_pos ht0).le (sq_nonneg ‖x‖); linarith)
      rw [hnorm] at h2
      have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
          cexp (π * I * (I * (t : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
        h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]))
      calc ‖φ w t‖ * ‖iteratedFDeriv ℝ q _ x‖
          ≤ (C * Real.exp (-π * t)) * (K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q)) :=
            mul_le_mul (hφ_bd w hw t ht) h3 (norm_nonneg _) (by positivity)
        _ = C * K * (1 + ‖x‖) ^ (d₀ * q) * (Real.exp (-π * t) * (1 + π * t) ^ q) := by ring
    rw [← (evalMultilinear v).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [evalMultilinear_apply, smul_apply, smul_eq_mul, hφH_eq t ht, G]
  have hdiff_int := differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioi hr
    (f := fun w t => φ w t * G t)
    (B := fun t => (C * K * (1 + ‖x‖) ^ (d₀ * q) * Mv) * (Real.exp (-π * t) * (1 + π * t) ^ q))
    (fun w hw => (hφ_meas w hw).mul hG_meas)
    (fun t ht => (hφ_diff t ht).mul (differentiableOn_const _))
    (hint_poly.const_mul _)
    (fun w hw t ht => by
      rw [norm_mul]
      calc ‖φ w t‖ * ‖G t‖
          ≤ (C * Real.exp (-π * t)) * (K * (1 + π * t) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv) :=
            mul_le_mul (hφ_bd w hw t ht) (hG_bd t ht) (norm_nonneg _) (by positivity)
        _ = (C * K * (1 + ‖x‖) ^ (d₀ * q) * Mv) * (Real.exp (-π * t) * (1 + π * t) ^ q) := by
            ring)
  exact hdiff_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (by linarith)) hrepr)

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a compact-interval
Gaussian integral piece `w ↦ seg (weight w, γ)`. -/
private lemma differentiableAt_seg_deriv {a b lam Mγ C r : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hr : 0 < r) {w₀ : ℂ} {wt : ℂ → ℝ → ℂ} {γ : ℝ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8, F w x =
      ∫ t in a..b, wt w t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    (hwt_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (wt w) (volume.restrict (Set.Ioc a b)))
    (hwt_diff : ∀ t ∈ Set.Ioc a b, DifferentiableOn ℂ (fun w => wt w t) (Metric.ball w₀ (2 * r)))
    (hwt_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ t ∈ Set.Ioc a b, ‖wt w t‖ ≤ C)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc a b)))
    (hγ_im : ∀ t ∈ Set.Ioc a b, lam ≤ (γ t).im)
    (hγ_norm : ∀ t ∈ Set.Ioc a b, ‖γ t‖ ≤ Mγ)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  let G : ℝ → ℂ := fun t =>
    iteratedFDeriv ℝ q (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x v
  obtain ⟨d₀, K, _, hK⟩ := norm_iteratedFDeriv_gaussian_le 8 q
  let Mv : ℝ := ∏ i, ‖v i‖
  let C_G : ℝ := K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q) * Mv
  have hG_bd : ∀ t ∈ Set.Ioc a b, ‖G t‖ ≤ C_G := by
    intro t ht
    have h1 := (iteratedFDeriv ℝ q (fun y : E8 =>
      cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x).le_opNorm v
    have him : 0 < (γ t).im := lt_of_lt_of_le hlam (hγ_im t ht)
    have h2 := hK (γ t) him x
    have hexp1 : Real.exp (-π * (γ t).im * ‖x‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have := mul_nonneg (mul_pos Real.pi_pos him).le (sq_nonneg ‖x‖); linarith)
    have hp : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * max 0 Mγ) ^ q :=
      pow_le_pow_left₀ (by positivity)
        (by gcongr; exact (hγ_norm t ht).trans (le_max_right 0 Mγ)) q
    have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
        cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
        K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
      h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]; gcongr))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Set.Ioc a b)) :=
    ((evalMultilinear v).continuous.comp (continuous_iteratedFDeriv_gaussian 8 q x))
      |>.comp_aestronglyMeasurable hγ_meas
  have hrepr : ∀ w ∈ Metric.ball w₀ (2 * r),
      iteratedFDeriv ℝ q (F w) x v = ∫ t in Set.Ioc a b, wt w t * G t := by
    intro w hw
    obtain ⟨f, hfx, _, hfd, _⟩ := exists_schwartzMap_seg hab hlam hC
      (hwt_meas w hw) (hwt_bd w hw) hγ_meas hγ_im hγ_norm
    have hFf : F w = f := by ext y; rw [hF_eq w hw y, hfx y]
    rw [hFf, ← evalMultilinear_apply v, hfd q x]
    have hint_vec : IntegrableOn (fun t : ℝ =>
        wt w t • iteratedFDeriv ℝ q
          (fun y : E8 => cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x)
        (Set.Ioc a b) volume := by
      refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := C * (K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q)))).mono'
        ((hwt_meas w hw).smul
          ((continuous_iteratedFDeriv_gaussian 8 q x).comp_aestronglyMeasurable hγ_meas)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_smul]
      have him : 0 < (γ t).im := lt_of_lt_of_le hlam (hγ_im t ht)
      have h2 := hK (γ t) him x
      have hexp1 : Real.exp (-π * (γ t).im * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have := mul_nonneg (mul_pos Real.pi_pos him).le (sq_nonneg ‖x‖); linarith)
      have hp : (1 + π * ‖γ t‖) ^ q ≤ (1 + π * max 0 Mγ) ^ q :=
        pow_le_pow_left₀ (by positivity)
          (by gcongr; exact (hγ_norm t ht).trans (le_max_right 0 Mγ)) q
      have h3 : ‖iteratedFDeriv ℝ q (fun y : E8 =>
          cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) x‖ ≤
          K * (1 + π * max 0 Mγ) ^ q * (1 + ‖x‖) ^ (d₀ * q) :=
        h2.trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans (by rw [mul_one]; gcongr))
      exact mul_le_mul (hwt_bd w hw t ht) h3 (norm_nonneg _) hC
    rw [← (evalMultilinear v).integral_comp_comm hint_vec]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    simp only [evalMultilinear_apply, smul_apply, smul_eq_mul, G]
  have hdiff_int := differentiableAt_integral_of_holomorphic_dominated measurableSet_Ioc hr
    (f := fun w t => wt w t * G t) (B := fun _ => C * C_G)
    (fun w hw => (hwt_meas w hw).mul hG_meas)
    (fun t ht => (hwt_diff t ht).mul (differentiableOn_const _))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (fun w hw t ht => by
      rw [norm_mul]
      exact mul_le_mul (hwt_bd w hw t ht) (hG_bd t ht) (norm_nonneg _) hC)
  exact hdiff_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (by linarith)) hrepr)

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a `TrectVal`
family on `ball w₀ (2 * r)`. -/
private lemma differentiableAt_Trect_deriv (s : Sector) {Y C r : ℝ} (hY : 0 < Y) (hC : 0 ≤ C)
    (hr : 0 < r) {w₀ : ℂ} {φ g3 : ℂ → ℍ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8,
      F w x = TrectVal s Y (φ w) (g3 w) (‖x‖ ^ 2))
    (hφ_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun u : ℝ => φ w (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi (min Y⁻¹ Y))))
    (hφ_diff : ∀ u ∈ Set.Ioi (min Y⁻¹ Y),
      DifferentiableOn ℂ (fun w => φ w (ofComplex (I * (u : ℂ)))) (Metric.ball w₀ (2 * r)))
    (hφ_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi (min Y⁻¹ Y),
      ‖φ w (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Icc (-1) 1)))
    (hg3_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      DifferentiableOn ℂ (fun w => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hg3_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  classical
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hsub_inv : Set.Ioi Y⁻¹ ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  let mkV : ℝ → ℂ → 𝓢(E8, ℂ) := fun c w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_vertPiece hYinv hC c ((hφ_meas w hw).mono_set hsub_inv)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hφ_bd w hw u (hsub_inv hu))).choose
    else 0
  have hmkV_eq : ∀ c w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkV c w y = ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro c w hw y
    simp only [mkV, hw, ↓reduceDIte]
    exact (exists_schwartzMap_vertPiece hYinv hC c ((hφ_meas w hw).mono_set hsub_inv)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact hφ_bd w hw u (hsub_inv hu))).choose_spec.1 y
  let mkUp : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_upPiece hY hC ((hφ_meas w hw).mono_set hsub_Y)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hφ_bd w hw t (hsub_Y ht))).choose
    else 0
  have hmkUp_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkUp w y = ∫ t in Set.Ioi Y, φ w (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y
    simp only [mkUp, hw, ↓reduceDIte]
    exact (exists_schwartzMap_upPiece hY hC ((hφ_meas w hw).mono_set hsub_Y)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hφ_bd w hw t (hsub_Y ht))).choose_spec.1 y
  have hmeasL : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun s : ℝ => g3 w (ofComplex (((s + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1) 0)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hmeasR : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun s : ℝ => g3 w (ofComplex (((s - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc 0 1)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  let mkL : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasL w hw)
        (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkL_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkL w y = ∫ t in (-1 : ℝ)..0, g3 w (ofComplex (((t + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkL, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasL w hw)
      (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  let mkR : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasR w hw)
        (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkR_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkR w y = ∫ t in (0 : ℝ)..1, g3 w (ofComplex (((t - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkR, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasR w hw)
      (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  have hdV : ∀ c : ℝ, DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkV c w) x v) w₀ := fun c =>
    differentiableAt_vertPiece_deriv hYinv hC hr c (hmkV_eq c)
      (fun w hw => (hφ_meas w hw).mono_set hsub_inv)
      (fun u hu => hφ_diff u (hsub_inv hu))
      (fun w hw u hu => hφ_bd w hw u (hsub_inv hu)) q x v
  have hdUp : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkUp w) x v) w₀ :=
    differentiableAt_upPiece_deriv hY hC hr hmkUp_eq
      (fun w hw => (hφ_meas w hw).mono_set hsub_Y)
      (fun t ht => hφ_diff t (hsub_Y ht))
      (fun w hw t ht => hφ_bd w hw t (hsub_Y ht)) q x v
  have hdL : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkL w) x v) w₀ :=
    differentiableAt_seg_deriv (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkL_eq hmeasL
      (fun t ht => hg3_diff (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hdR : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkR w) x v) w₀ :=
    differentiableAt_seg_deriv (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkR_eq hmeasR
      (fun t ht => hg3_diff (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hcomb : DifferentiableAt ℂ (fun w =>
      (1 / 2 : ℂ) * ((-s.sign * I) * (iteratedFDeriv ℝ q (mkV (-1) w) x v +
        iteratedFDeriv ℝ q (mkV 1 w) x v - 2 * iteratedFDeriv ℝ q (mkV 0 w) x v) +
        iteratedFDeriv ℝ q (mkL w) x v - iteratedFDeriv ℝ q (mkR w) x v +
        (2 * I : ℂ) * iteratedFDeriv ℝ q (mkUp w) x v)) w₀ :=
    (differentiableAt_const _).mul
      ((((((differentiableAt_const _).mul (((hdV (-1)).add (hdV 1)).sub
        ((differentiableAt_const _).mul (hdV 0)))).add hdL).sub hdR).add
        ((differentiableAt_const _).mul hdUp)))
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w₀ (by linarith : 0 < 2 * r)] with w hw
  have hFw : F w = (1 / 2 : ℂ) •
      ((-s.sign * I) • (mkV (-1) w + mkV 1 w - (2 : ℂ) • mkV 0 w) +
        mkL w - mkR w + (2 * I : ℂ) • mkUp w) := by
    ext y
    rw [hF_eq w hw y]
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, hmkV_eq _ w hw, hmkUp_eq w hw,
      hmkL_eq w hw, hmkR_eq w hw, TrectVal, TraysVal, TvertVal, ThorLVal, ThorRVal, TupVal]
    have hpull_v : ∀ c : ℝ,
        cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          (∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
          ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro c; rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hYinv.trans hu).ne'
      have he : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) =
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        field_simp [huC]; ring_nf; rw [Complex.I_sq]; ring
      rw [← he]; ring
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [← hpull_v (-1), ← hpull_v 1, ← hpull_v 0, h0, hm, hp]; ring
  rw [hFw]
  have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_add q f₁ f₂ x v
  have hsub_l : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ - f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v - iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_sub q f₁ f₂ x v
  have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
    iteratedFDeriv_schwartz_smul q a f₁ x v
  simp only [hlin, hsub_l, hsmul_l]

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a
`TrectDetourVertVal` family on `ball w₀ (2 * r)`. -/
private lemma differentiableAt_TrectDetourVert_deriv (s : Sector) {Y Ytop C r : ℝ}
    (hY : 0 < Y) (hYtop : Y⁻¹ < Ytop) (hC : 0 ≤ C) (hr : 0 < r)
    {w₀ : ℂ} {φ g3 : ℂ → ℍ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8,
      F w x = TrectDetourVertVal s Y Ytop (φ w) (g3 w) (‖x‖ ^ 2))
    (hbot_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hbot_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + (Y⁻¹ : ℂ) * I))‖ ≤ C)
    (hleft_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun y : ℝ => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (volume.restrict (Set.Ioc Y⁻¹ Ytop)))
    (hleft_diff : ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hleft_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ y ∈ Set.Ioc Y⁻¹ Ytop,
      ‖φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (htop_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun u : ℝ => φ w (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi (min Ytop Y))))
    (hray_diff : ∀ u ∈ Set.Ioi (min Ytop Y),
      DifferentiableOn ℂ (fun w => φ w (ofComplex (I * (u : ℂ)))) (Metric.ball w₀ (2 * r)))
    (hray_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi (min Ytop Y),
      ‖φ w (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Icc (-1) 1)))
    (hg3_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      DifferentiableOn ℂ (fun w => g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hg3_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖g3 w (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  classical
  have hYinv : 0 < Y⁻¹ := inv_pos.mpr hY
  have hYtop0 : 0 < Ytop := hYinv.trans hYtop
  have hsign1 : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  have hsub_top : Set.Ioi Ytop ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Ytop Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  let lam_v : ℝ := Y⁻¹ / ((1 / 3 : ℝ) ^ 2 + Ytop ^ 2)
  have hlam_v : 0 < lam_v := by positivity
  -- Helper building a holomorphic detoured vertical piece for shift `c`
  have hpiece_V : ∀ c : ℝ, ∃ FV : ℂ → 𝓢(E8, ℂ),
      (∀ w ∈ Metric.ball w₀ (2 * r), ∀ y : E8,
        FV w y = cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          TvertDetourVal s Y Ytop (φ w) (‖y‖ ^ 2)) ∧
      DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (FV w) x v) w₀ := by
    intro c
    let mkB : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
          (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
          (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
          (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
          (by
            refine (continuous_const.mul (Continuous.inv₀
              ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
              |>.aestronglyMeasurable.mul (hbot_meas w hw)
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => by
            have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
              (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
              (by simp) (by simpa using hYtop.le)
            rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
            exact mul_le_mul hp.2.2 (hbot_bd w hw t ht) (norm_nonneg _) (by positivity))
          (by
            refine (continuous_const.sub (Continuous.inv₀
              (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simpa using hYtop.le)).1)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simpa using hYtop.le)).2.1)).choose
      else 0
    have hmkB_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkB w y =
        ∫ t in (-1 / 3 : ℝ)..0, (-s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I))) *
          cexp (π * I * ((c : ℂ) - ((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkB, hw, ↓reduceDIte]
      exact (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
        (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
        (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
        (by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (hbot_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simpa using hYtop.le)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hbot_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simpa using hYtop.le)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simpa using hYtop.le)).2.1)).choose_spec.1 y
    let mkLf : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_seg (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := |c| + Y)
          (C := Y ^ 4 * C) hYtop.le hlam_v (by positivity)
          (w := fun t : ℝ => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
          (γ := fun t : ℝ => (c : ℂ) - ((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
          (by
            refine (continuous_const.mul (Continuous.inv₀
              ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
              fun t => pow_ne_zero 4 ?_)).aestronglyMeasurable.mul (hleft_meas w hw)
            intro h; have := congrArg Complex.re h; norm_num at this)
          (fun t ht => by
            have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
              (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)
            rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
            exact mul_le_mul hp.2.2 (hleft_bd w hw t ht) (norm_nonneg _) (by positivity))
          (by
            refine (continuous_const.sub (Continuous.inv₀
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => ?_))
              |>.aestronglyMeasurable
            intro h; have := congrArg Complex.re h; norm_num at this)
          (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)).1)
          (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)).2.1)).choose
      else 0
    have hmkLf_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkLf w y =
        ∫ t in Y⁻¹..Ytop, (-s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I))) *
          cexp (π * I * ((c : ℂ) - ((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkLf, hw, ↓reduceDIte]
      exact (exists_schwartzMap_seg (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) hYtop.le hlam_v (by positivity)
        (w := fun t : ℝ => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
        (γ := fun t : ℝ => (c : ℂ) - ((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
        (by
          refine (continuous_const.mul (Continuous.inv₀
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
            fun t => pow_ne_zero 4 ?_)).aestronglyMeasurable.mul (hleft_meas w hw)
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => by
          have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hleft_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => ?_))
            |>.aestronglyMeasurable
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)).2.1)).choose_spec.1 y
    let mkT : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
          (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
          (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
          (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
          (by
            refine (continuous_const.mul (Continuous.inv₀
              ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
              |>.aestronglyMeasurable.mul (htop_meas w hw)
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => by
            have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
              (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
              (by simpa using hYtop.le) (by simp)
            rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
            exact mul_le_mul hp.2.2 (htop_bd w hw t ht) (norm_nonneg _) (by positivity))
          (by
            refine (continuous_const.sub (Continuous.inv₀
              (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
            intro h; have := congrArg Complex.im h; simp at this; linarith)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simpa using hYtop.le) (by simp)).1)
          (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simpa using hYtop.le) (by simp)).2.1)).choose
      else 0
    have hmkT_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkT w y =
        ∫ t in (-1 / 3 : ℝ)..0, (-s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I))) *
          cexp (π * I * ((c : ℂ) - ((t : ℂ) + (Ytop : ℂ) * I)⁻¹) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkT, hw, ↓reduceDIte]
      exact (exists_schwartzMap_seg (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity)
        (w := fun t : ℝ => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
        (γ := fun t : ℝ => (c : ℂ) - ((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
        (by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (htop_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simpa using hYtop.le) (by simp)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (htop_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simpa using hYtop.le) (by simp)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simpa using hYtop.le) (by simp)).2.1)).choose_spec.1 y
    let mkRay : ℂ → 𝓢(E8, ℂ) := fun w =>
      if hw : w ∈ Metric.ball w₀ (2 * r) then
        (exists_schwartzMap_vertPiece hYtop0 hC c ((hray_meas w hw).mono_set hsub_top)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact hray_bd w hw u (hsub_top hu))).choose
      else 0
    have hmkRay_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkRay w y =
        ∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      intro w hw y; simp only [mkRay, hw, ↓reduceDIte]
      exact (exists_schwartzMap_vertPiece hYtop0 hC c ((hray_meas w hw).mono_set hsub_top)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hray_bd w hw u (hsub_top hu))).choose_spec.1 y
    have hdB : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkB w) x v) w₀ :=
      differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity) hr hmkB_eq
        (fun w hw => by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (hbot_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (differentiableOn_const _).mul (hbot_diff t ht))
        (fun w hw t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simp) (by simpa using hYtop.le)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hbot_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simpa using hYtop.le)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Y⁻¹ : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simpa using hYtop.le)).2.1) q x v
    have hdLf : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkLf w) x v) w₀ :=
      differentiableAt_seg_deriv (a := Y⁻¹) (b := Ytop) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) hYtop.le hlam_v (by positivity) hr hmkLf_eq
        (fun w hw => by
          refine (continuous_const.mul (Continuous.inv₀
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 4)
            fun t => pow_ne_zero 4 ?_)).aestronglyMeasurable.mul (hleft_meas w hw)
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => (differentiableOn_const _).mul (hleft_diff t ht))
        (fun w hw t ht => by
          have hp := inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
            (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (hleft_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t => ?_))
            |>.aestronglyMeasurable
          intro h; have := congrArg Complex.re h; norm_num at this)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((-1 / 3 : ℂ) + (t : ℂ) * I)
          (by simp; norm_num) (by simpa using ht.1.le) (by simpa using ht.2)).2.1) q x v
    have hdT : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkT w) x v) w₀ :=
      differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := lam_v) (Mγ := |c| + Y)
        (C := Y ^ 4 * C) (by norm_num) hlam_v (by positivity) hr hmkT_eq
        (fun w hw => by
          refine (continuous_const.mul (Continuous.inv₀
            ((Complex.continuous_ofReal.add continuous_const).pow 4) fun t => pow_ne_zero 4 ?_))
            |>.aestronglyMeasurable.mul (htop_meas w hw)
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (differentiableOn_const _).mul (htop_diff t ht))
        (fun w hw t ht => by
          have hp := inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
            (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
            (by simpa using hYtop.le) (by simp)
          rw [norm_mul, norm_mul, norm_neg, hsign1, one_mul]
          exact mul_le_mul hp.2.2 (htop_bd w hw t ht) (norm_nonneg _) (by positivity))
        (by
          refine (continuous_const.sub (Continuous.inv₀
            (Complex.continuous_ofReal.add continuous_const) fun t => ?_)).aestronglyMeasurable
          intro h; have := congrArg Complex.im h; simp at this; linarith)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simpa using hYtop.le) (by simp)).1)
        (fun t ht => (inv_detour_props hY Ytop c ((t : ℂ) + (Ytop : ℂ) * I)
          (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simpa using hYtop.le) (by simp)).2.1) q x v
    have hdRay : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkRay w) x v) w₀ :=
      differentiableAt_vertPiece_deriv hYtop0 hC hr c hmkRay_eq
        (fun w hw => (hray_meas w hw).mono_set hsub_top)
        (fun u hu => hray_diff u (hsub_top hu))
        (fun w hw u hu => hray_bd w hw u (hsub_top hu)) q x v
    let FV : ℂ → 𝓢(E8, ℂ) := fun w => -mkB w + (I : ℂ) • mkLf w + mkT w + (-s.sign * I) • mkRay w
    refine ⟨FV, fun w hw y => ?_, ?_⟩
    · simp only [FV, add_apply, neg_apply, smul_apply, smul_eq_mul, hmkB_eq w hw, hmkLf_eq w hw,
        hmkT_eq w hw, hmkRay_eq w hw, TvertDetourVal]
      have hpull : ∀ (a b : ℝ) (g γ : ℝ → ℂ),
          cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
            (∫ t in a..b, g t * cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
            ∫ t in a..b, g t * cexp (π * I * ((c : ℂ) + γ t) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
        intro a b g γ; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        have he : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
            cexp (π * I * γ t * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
            cexp (π * I * ((c : ℂ) + γ t) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← he]; ring
      have hpull_r : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          (∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
          ∫ u in Set.Ioi Ytop, ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hYtop0.trans hu).ne'
        have he : cexp (π * I * (c : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) =
            cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          field_simp [huC]; ring_nf; rw [Complex.I_sq]; ring
        rw [← he]; ring
      have hb := hpull (-1 / 3) 0
        (fun t => -s.sign * (((t : ℂ) + (Y⁻¹ : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Y⁻¹ : ℂ) * I)))
        (fun t => -((t : ℂ) + (Y⁻¹ : ℂ) * I)⁻¹)
      have hl := hpull Y⁻¹ Ytop
        (fun t => -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)))
        (fun t => -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹)
      have ht := hpull (-1 / 3) 0
        (fun t => -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)))
        (fun t => -((t : ℂ) + (Ytop : ℂ) * I)⁻¹)
      simp only [← sub_eq_add_neg] at hb hl ht
      rw [mul_add, mul_add, mul_add, mul_neg, hb, mul_left_comm _ I, hl, ht,
        mul_left_comm _ (-s.sign * I), hpull_r]
    · have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
          iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
            iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
        iteratedFDeriv_schwartz_add q f₁ f₂ x v
      have hneg_l : ∀ (f₁ : 𝓢(E8, ℂ)),
          iteratedFDeriv ℝ q (-f₁ : 𝓢(E8, ℂ)) x v = -iteratedFDeriv ℝ q f₁ x v := fun f₁ =>
        iteratedFDeriv_schwartz_neg q f₁ x v
      have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
          iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
        iteratedFDeriv_schwartz_smul q a f₁ x v
      have heq : (fun w => iteratedFDeriv ℝ q (FV w) x v) = fun w =>
          -iteratedFDeriv ℝ q (mkB w) x v + I * iteratedFDeriv ℝ q (mkLf w) x v +
            iteratedFDeriv ℝ q (mkT w) x v + (-s.sign * I) * iteratedFDeriv ℝ q (mkRay w) x v := by
        ext w; simp only [FV, hlin, hneg_l, hsmul_l]
      rw [heq]
      exact (((hdB.neg.add ((differentiableAt_const _).mul hdLf)).add hdT).add
        ((differentiableAt_const _).mul hdRay))
  obtain ⟨FVm, hFVm_eq, hdVm⟩ := hpiece_V (-1)
  obtain ⟨FVp, hFVp_eq, hdVp⟩ := hpiece_V 1
  obtain ⟨FV0, hFV0_eq, hdV0⟩ := hpiece_V 0
  -- Upper ray and horizontal segments
  let mkUp : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_upPiece hY hC ((hray_meas w hw).mono_set hsub_Y)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact hray_bd w hw t (hsub_Y ht))).choose
    else 0
  have hmkUp_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkUp w y = ∫ t in Set.Ioi Y, φ w (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUp, hw, ↓reduceDIte]
    exact (exists_schwartzMap_upPiece hY hC ((hray_meas w hw).mono_set hsub_Y)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hray_bd w hw t (hsub_Y ht))).choose_spec.1 y
  have hmeasL : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun t : ℝ => g3 w (ofComplex (((t + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1) 0)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hmeasR : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun t : ℝ => g3 w (ofComplex (((t - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
        (volume.restrict (Set.Ioc 0 1)) := fun w hw =>
    (hg3_meas w hw).comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  let mkL : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasL w hw)
        (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkL_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkL w y = ∫ t in (-1 : ℝ)..0, g3 w (ofComplex (((t + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkL, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasL w hw)
      (fun t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  let mkR : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
          (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
        (by norm_num) hY hC (hmeasR w hw)
        (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => by
          calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
            _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
            _ ≤ 1 + Y := by
                have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
                linarith)).choose
    else 0
  have hmkR_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8),
      mkR w y = ∫ t in (0 : ℝ)..1, g3 w (ofComplex (((t - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Y : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkR, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Y : ℂ) * I)
        (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y) (C := C)
      (by norm_num) hY hC (hmeasR w hw)
      (fun t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
              linarith)).choose_spec.1 y
  have hdUp : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkUp w) x v) w₀ :=
    differentiableAt_upPiece_deriv hY hC hr hmkUp_eq
      (fun w hw => (hray_meas w hw).mono_set hsub_Y)
      (fun t ht => hray_diff t (hsub_Y ht))
      (fun w hw t ht => hray_bd w hw t (hsub_Y ht)) q x v
  have hdL : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkL w) x v) w₀ :=
    differentiableAt_seg_deriv (a := -1) (b := 0) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkL_eq hmeasL
      (fun t ht => hg3_diff (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hdR : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (mkR w) x v) w₀ :=
    differentiableAt_seg_deriv (a := 0) (b := 1) (lam := Y) (Mγ := 1 + Y)
      (by norm_num) hY hC hr hmkR_eq hmeasR
      (fun t ht => hg3_diff (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun w hw t ht => hg3_bd w hw (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => by
        calc ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ ‖(t : ℂ)‖ + ‖(Y : ℂ) * I‖ := norm_add_le _ _
          _ = |t| + Y := by simp [Complex.norm_real, Real.norm_of_nonneg hY.le]
          _ ≤ 1 + Y := by
              have : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩; linarith)
      q x v
  have hcomb : DifferentiableAt ℂ (fun w =>
      (1 / 2 : ℂ) * (iteratedFDeriv ℝ q (FVm w) x v + iteratedFDeriv ℝ q (FVp w) x v -
        2 * iteratedFDeriv ℝ q (FV0 w) x v + iteratedFDeriv ℝ q (mkL w) x v -
        iteratedFDeriv ℝ q (mkR w) x v +
        (2 * I : ℂ) * iteratedFDeriv ℝ q (mkUp w) x v)) w₀ :=
    (differentiableAt_const _).mul
      (((((hdVm.add hdVp).sub ((differentiableAt_const _).mul hdV0)).add hdL).sub hdR).add
        ((differentiableAt_const _).mul hdUp))
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w₀ (by linarith : 0 < 2 * r)] with w hw
  have hFw : F w = (1 / 2 : ℂ) •
      (FVm w + FVp w - (2 : ℂ) • FV0 w + mkL w - mkR w + (2 * I : ℂ) • mkUp w) := by
    ext y
    rw [hF_eq w hw y]
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, hFVm_eq w hw, hFVp_eq w hw,
      hFV0_eq w hw, hmkL_eq w hw, hmkR_eq w hw, hmkUp_eq w hw, TrectDetourVertVal,
      ThorLVal, ThorRVal, TupVal]
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [h0, hm, hp]; ring
  rw [hFw]
  have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_add q f₁ f₂ x v
  have hsub_l : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ - f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v - iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_sub q f₁ f₂ x v
  have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
    iteratedFDeriv_schwartz_smul q a f₁ x v
  simp only [hlin, hsub_l, hsmul_l]

/-- Universal parametric holomorphy of `w ↦ iteratedFDeriv ℝ q (F w) x v` for a
`TrectDetourBothVal` family at height `Y = 1` on `ball w₀ (2 * r)`. -/
private lemma differentiableAt_TrectDetourBoth_one_deriv (s : Sector) {Ytop C r : ℝ}
    (hYtop : 1 < Ytop) (hC : 0 ≤ C) (hr : 0 < r)
    {w₀ : ℂ} {φ g3 : ℂ → ℍ → ℂ} {F : ℂ → 𝓢(E8, ℂ)}
    (hF_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x : E8,
      F w x = TrectDetourBothVal s 1 Ytop (φ w) (g3 w) (‖x‖ ^ 2))
    (hbot_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + I))) (Metric.ball w₀ (2 * r)))
    (hbot_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + I))‖ ≤ C)
    (hleft_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun y : ℝ => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (volume.restrict (Set.Ioc 1 Ytop)))
    (hleft_diff : ∀ y ∈ Set.Ioc 1 Ytop,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (hleft_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ y ∈ Set.Ioc 1 Ytop,
      ‖φ w (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_diff : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      DifferentiableOn ℂ (fun w => φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
        (Metric.ball w₀ (2 * r)))
    (htop_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ w (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun u : ℝ => φ w (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi Ytop)))
    (hray_diff : ∀ u ∈ Set.Ioi Ytop,
      DifferentiableOn ℂ (fun w => φ w (ofComplex (I * (u : ℂ)))) (Metric.ball w₀ (2 * r)))
    (hray_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ u ∈ Set.Ioi Ytop,
      ‖φ w (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : ∀ w ∈ Metric.ball w₀ (2 * r),
      AEStronglyMeasurable (fun x : ℝ => g3 w (ofComplex ((x : ℂ) + I)))
        (volume.restrict (Set.Icc (-1) 1)))
    (hg3_diff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      DifferentiableOn ℂ (fun w => g3 w (ofComplex ((x : ℂ) + I))) (Metric.ball w₀ (2 * r)))
    (hg3_bd : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖g3 w (ofComplex ((x : ℂ) + I))‖ ≤ C)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀ := by
  classical
  have hYtop0 : 0 < Ytop := zero_lt_one.trans hYtop
  -- Decompose `F w` as a `TrectDetourVertVal` family for a modified kernel `φ_mod` (vanishing on
  -- the ray segment `i (1, Ytop)`) plus the three segments of the upper detour.
  have hnorm_u : ∀ z : ℂ, |z.re| ≤ 1 / 3 → 0 ≤ z.im → z.im ≤ Ytop → ‖z‖ ≤ 1 / 3 + Ytop := by
    intro z hre hz1 hz2
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = |z.re| + z.im := by rw [abs_of_nonneg hz1]
      _ ≤ 1 / 3 + Ytop := by linarith
  let mkUB : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + I)
          (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
        (by norm_num) zero_lt_one hC (hbot_meas w hw) (hbot_bd w hw)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simp)
        (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simp) (by simpa using hYtop.le))).choose
    else 0
  have hmkUB_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkUB w y =
      ∫ t in (-1 / 3 : ℝ)..0, φ w (ofComplex ((t : ℂ) + I)) *
        cexp (π * I * ((t : ℂ) + I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUB, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + I)
        (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
      (by norm_num) zero_lt_one hC (hbot_meas w hw) (hbot_bd w hw)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simp)
      (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
        (by simp) (by simpa using hYtop.le))).choose_spec.1 y
  let mkUL : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (-1 / 3 : ℂ) + (t : ℂ) * I)
          (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
        hYtop.le zero_lt_one hC (hleft_meas w hw) (hleft_bd w hw)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
        (fun t ht => by simpa using ht.1.le)
        (fun t ht => hnorm_u _ (by simp; norm_num) (by simpa using (zero_lt_one.trans ht.1).le)
          (by simpa using ht.2))).choose
    else 0
  have hmkUL_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkUL w y =
      ∫ t in (1 : ℝ)..Ytop, φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
        cexp (π * I * ((-1 / 3 : ℂ) + (t : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUL, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (-1 / 3 : ℂ) + (t : ℂ) * I)
        (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
      hYtop.le zero_lt_one hC (hleft_meas w hw) (hleft_bd w hw)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
      (fun t ht => by simpa using ht.1.le)
      (fun t ht => hnorm_u _ (by simp; norm_num) (by simpa using (zero_lt_one.trans ht.1).le)
        (by simpa using ht.2))).choose_spec.1 y
  let mkUT : ℂ → 𝓢(E8, ℂ) := fun w =>
    if hw : w ∈ Metric.ball w₀ (2 * r) then
      (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Ytop : ℂ) * I)
          (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
        (by norm_num) zero_lt_one hC (htop_meas w hw) (htop_bd w hw)
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
        (fun _ _ => by simpa using hYtop.le)
        (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
          (by simpa using hYtop0.le) (by simp))).choose
    else 0
  have hmkUT_eq : ∀ w (hw : w ∈ Metric.ball w₀ (2 * r)) (y : E8), mkUT w y =
      ∫ t in (-1 / 3 : ℝ)..0, φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
        cexp (π * I * ((t : ℂ) + (Ytop : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    intro w hw y; simp only [mkUT, hw, ↓reduceDIte]
    exact (exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + (Ytop : ℂ) * I)
        (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
      (by norm_num) zero_lt_one hC (htop_meas w hw) (htop_bd w hw)
      (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
      (fun _ _ => by simpa using hYtop.le)
      (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
        (by simpa using hYtop0.le) (by simp))).choose_spec.1 y
  have hdUB := differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop)
    (by norm_num) zero_lt_one hC hr hmkUB_eq hbot_meas hbot_diff hbot_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp)
    (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp) (by simpa using hYtop.le)) q x v
  have hdUL := differentiableAt_seg_deriv (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop)
    hYtop.le zero_lt_one hC hr hmkUL_eq hleft_meas hleft_diff hleft_bd
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
    (fun t ht => by simpa using ht.1.le)
    (fun t ht => hnorm_u _ (by simp; norm_num) (by simpa using (zero_lt_one.trans ht.1).le)
      (by simpa using ht.2)) q x v
  have hdUT := differentiableAt_seg_deriv (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop)
    (by norm_num) zero_lt_one hC hr hmkUT_eq htop_meas htop_diff htop_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simpa using hYtop.le)
    (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simpa using hYtop0.le) (by simp)) q x v
  let φ_mod : ℂ → ℍ → ℂ := fun w z =>
    if z.re = 0 ∧ 1 < z.im ∧ z.im < Ytop then 0 else φ w z
  have hmod_bot : ∀ w (t : ℝ), φ_mod w (ofComplex ((t : ℂ) + I)) = φ w (ofComplex ((t : ℂ) + I)) :=
    fun w t => by
      have him : (ofComplex ((t : ℂ) + I)).im = 1 := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]; simp
      simp [φ_mod, him]
  have hmod_left : ∀ w (t : ℝ), 0 < t →
      φ_mod w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) =
        φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) := fun w t ht => by
    have hre : (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)).re = -1 / 3 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht)]; simp
    have hne : (-1 / 3 : ℝ) ≠ 0 := by norm_num
    simp [φ_mod, hre, hne]
  have hmod_top : ∀ w (t : ℝ),
      φ_mod w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) =
        φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) := fun w t => by
    have him : (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)).im = Ytop := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hYtop0)]; simp
    simp [φ_mod, him]
  have hmod_ray_gt : ∀ w (u : ℝ), Ytop < u →
      φ_mod w (ofComplex (I * (u : ℂ))) = φ w (ofComplex (I * (u : ℂ))) := fun w u hu => by
    have him : (ofComplex (I * (u : ℂ))).im = u := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hYtop0.trans hu)]; simp
    simp [φ_mod, him, not_lt.mpr hu.le]
  have hmod_ray_lt : ∀ w (u : ℝ), 1 < u → u < Ytop →
      φ_mod w (ofComplex (I * (u : ℂ))) = 0 := fun w u hu1 hu2 => by
    have hre : (ofComplex (I * (u : ℂ))).re = 0 := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using zero_lt_one.trans hu1)]; simp
    have him : (ofComplex (I * (u : ℂ))).im = u := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using zero_lt_one.trans hu1)]; simp
    simp [φ_mod, hre, him, hu1, hu2]
  have hmod_ray_eq : ∀ w, φ_mod w (ofComplex (I * (Ytop : ℂ))) =
      φ w (ofComplex ((0 : ℂ) + (Ytop : ℂ) * I)) := fun w => by
    have h1 : I * (Ytop : ℂ) = (0 : ℂ) + (Ytop : ℂ) * I := by ring
    rw [h1]; simpa using hmod_top w 0
  -- With `φ_mod`, the upper ray term of `TrectDetourVertVal` is exactly the ray part of the
  -- detour, so `TrectDetourBothVal s 1 Ytop φ g3` is `TrectDetourVertVal s 1 Ytop φ_mod g3`
  -- minus the bottom segment plus `I` times the left segment plus the top segment.
  let F_rem : ℂ → 𝓢(E8, ℂ) := fun w => F w - (-mkUB w + (I : ℂ) • mkUL w + mkUT w)
  have hF_rem_eq : ∀ w ∈ Metric.ball w₀ (2 * r), ∀ y : E8,
      F_rem w y = TrectDetourVertVal s 1 Ytop (φ_mod w) (g3 w) (‖y‖ ^ 2) := by
    intro w hw y
    simp only [F_rem, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul,
      hF_eq w hw, hmkUB_eq w hw, hmkUL_eq w hw, hmkUT_eq w hw,
      TrectDetourBothVal, TrectDetourVertVal, TvertDetourVal, TupDetourVal, TupVal,
      inv_one, Complex.ofReal_one, one_mul]
    have hbot_c : (∫ t in (-1 / 3 : ℝ)..0,
        -s.sign * (((t : ℂ) + I) ^ 4)⁻¹ * φ_mod w (ofComplex ((t : ℂ) + I)) *
          cexp (π * I * -((t : ℂ) + I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in (-1 / 3 : ℝ)..0,
          -s.sign * (((t : ℂ) + I) ^ 4)⁻¹ * φ w (ofComplex ((t : ℂ) + I)) *
            cexp (π * I * -((t : ℂ) + I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by rw [hmod_bot]
    have hleft_c : (∫ t in (1 : ℝ)..Ytop,
        -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ_mod w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
          cexp (π * I * -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in (1 : ℝ)..Ytop,
          -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
            cexp (π * I * -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hYtop.le] at ht
        rw [hmod_left w t (zero_lt_one.trans_le ht.1)]
    have htop_c : (∫ t in (-1 / 3 : ℝ)..0,
        -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ_mod w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
          cexp (π * I * -((t : ℂ) + (Ytop : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in (-1 / 3 : ℝ)..0,
          -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
            φ w (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
            cexp (π * I * -((t : ℂ) + (Ytop : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by rw [hmod_top]
    have hray_v : (∫ u in Set.Ioi Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ_mod w (ofComplex (I * (u : ℂ))) *
          cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
        ∫ u in Set.Ioi Ytop,
          ((u : ℂ) ^ 4)⁻¹ * φ w (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hmod_ray_gt w u hu]
    have hray_u : (∫ t in Set.Ioi (1 : ℝ),
        φ_mod w (ofComplex (I * (t : ℂ))) *
          cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in Set.Ioi Ytop,
          φ w (ofComplex (I * (t : ℂ))) *
            cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 Ytop ∪ Set.Ioi Ytop :=
        (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
      have hzero_Ioc : (∫ t in Set.Ioc 1 Ytop,
          φ_mod w (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) = 0 := by
        rw [setIntegral_congr_ae measurableSet_Ioc (g := fun _ => (0 : ℂ)) ?_]
        · simp
        · have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by
            rw [ae_iff]; simp
          filter_upwards [hne] with t hnt ht
          rw [hmod_ray_lt w t ht.1 (lt_of_le_of_ne ht.2 hnt), zero_mul]
      have hint_Ioc : IntegrableOn (fun t : ℝ =>
          φ_mod w (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)))
          (Set.Ioc 1 Ytop) volume := by
        refine (integrableOn_zero (μ := volume) (s := Set.Ioc 1 Ytop)).congr_fun_ae ?_
        have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hnt
        rw [hmod_ray_lt w t ht.1 (lt_of_le_of_ne ht.2 hnt), zero_mul]
      have hint_Ioi : IntegrableOn (fun t : ℝ =>
          φ_mod w (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)))
          (Set.Ioi Ytop) volume := by
        refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Ytop).const_mul
          C).mono' ?_ ?_
        · refine ((hray_meas w hw).congr ?_).mul
            ((Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
              ).aestronglyMeasurable)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hmod_ray_gt w t ht).symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hmod_ray_gt w t ht, norm_mul, Complex.norm_exp]
          have hre : (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)).re = -π * t * ‖y‖ ^ 2 := by
            rw [show (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = ((-π * t * ‖y‖ ^ 2 : ℝ) : ℂ) by
              push_cast; ring, Complex.ofReal_re]
          rw [hre]
          have he1 : Real.exp (-π * t * ‖y‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have := mul_nonneg (mul_pos Real.pi_pos (hYtop0.trans ht)).le (sq_nonneg ‖y‖)
              linarith)
          calc ‖φ w (ofComplex (I * (t : ℂ)))‖ * Real.exp (-π * t * ‖y‖ ^ 2)
              ≤ (C * Real.exp (-π * t)) * 1 :=
                mul_le_mul (hray_bd w hw t ht) he1 (Real.exp_pos _).le (by positivity)
            _ = C * Real.exp (-π * t) := mul_one _
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_Ioc hint_Ioi, hzero_Ioc, zero_add]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hmod_ray_gt w t ht]
    rw [hbot_c, hleft_c, htop_c, hray_v, hray_u]; ring
  have hC_mod : ∀ w ∈ Metric.ball w₀ (2 * r),
      ‖φ w (ofComplex ((0 : ℂ) + (Ytop : ℂ) * I))‖ ≤
        (C * Real.exp (π * Ytop)) * Real.exp (-π * Ytop) := by
    intro w hw
    have hprod : Real.exp (π * Ytop) * Real.exp (-π * Ytop) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_assoc, hprod, mul_one]
    exact htop_bd w hw 0 ⟨by norm_num, le_rfl⟩
  let C' : ℝ := C * Real.exp (π * Ytop)
  have hC_le_C' : C ≤ C' := by
    have : 1 ≤ Real.exp (π * Ytop) := Real.one_le_exp (by positivity)
    dsimp only [C']; nlinarith
  have hd_rem : DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F_rem w) x v) w₀ := by
    refine differentiableAt_TrectDetourVert_deriv s (Y := 1) (Ytop := Ytop) (C := C')
      zero_lt_one (by simpa using hYtop) (by positivity) hr hF_rem_eq
      (fun w hw => by simpa [hmod_bot] using hbot_meas w hw)
      (fun t ht => by simpa [hmod_bot] using hbot_diff t ht)
      (fun w hw t ht => by
        simpa [hmod_bot] using (hbot_bd w hw t ht).trans hC_le_C')
      (fun w hw => by
        simp only [inv_one]
        refine (hleft_meas w hw).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (hmod_left w t (zero_lt_one.trans ht.1)).symm)
      (fun t ht => by
        simp only [inv_one] at ht
        have h0 : 0 < t := zero_lt_one.trans ht.1
        simpa [hmod_left _ t h0] using hleft_diff t ht)
      (fun w hw t ht => by
        simp only [inv_one] at ht
        have h0 : 0 < t := zero_lt_one.trans ht.1
        rw [hmod_left w t h0]; exact (hleft_bd w hw t ht).trans hC_le_C')
      (fun w hw => by simpa [hmod_top] using htop_meas w hw)
      (fun t ht => by simpa [hmod_top] using htop_diff t ht)
      (fun w hw t ht => by simpa [hmod_top] using (htop_bd w hw t ht).trans hC_le_C')
      (fun w hw => by
        rw [min_eq_right hYtop.le]
        have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 Ytop ∪ Set.Ioi Ytop :=
          (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
        rw [hunion]
        refine aestronglyMeasurable_union_iff.mpr ⟨?_, ?_⟩
        · refine aestronglyMeasurable_zero.congr ?_
          have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by rw [ae_iff]; simp
          filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hnt
          exact (hmod_ray_lt w t ht.1 (lt_of_le_of_ne ht.2 hnt)).symm
        · refine (hray_meas w hw).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hmod_ray_gt w t ht).symm)
      (fun u hu => by
        rw [min_eq_right hYtop.le] at hu
        rcases lt_trichotomy u Ytop with hlt | rfl | hgt
        · simp [hmod_ray_lt _ u hu hlt]
        · simpa [hmod_ray_eq] using htop_diff 0 ⟨by norm_num, le_rfl⟩
        · simpa [hmod_ray_gt _ u hgt] using hray_diff u hgt)
      (fun w hw u hu => by
        rw [min_eq_right hYtop.le] at hu
        rcases lt_trichotomy u Ytop with hlt | rfl | hgt
        · rw [hmod_ray_lt w u hu hlt, norm_zero]; positivity
        · rw [hmod_ray_eq]; exact hC_mod w hw
        · rw [hmod_ray_gt w u hgt]
          exact (hray_bd w hw u hgt).trans
            (mul_le_mul_of_nonneg_right hC_le_C' (Real.exp_pos _).le))
      (fun w hw => by simpa using hg3_meas w hw)
      (fun t ht => by simpa using hg3_diff t ht)
      (fun w hw t ht => by simpa using (hg3_bd w hw t ht).trans hC_le_C') q x v
  have hlin : ∀ (f₁ f₂ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (f₁ + f₂ : 𝓢(E8, ℂ)) x v =
        iteratedFDeriv ℝ q f₁ x v + iteratedFDeriv ℝ q f₂ x v := fun f₁ f₂ =>
    iteratedFDeriv_schwartz_add q f₁ f₂ x v
  have hneg_l : ∀ (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (-f₁ : 𝓢(E8, ℂ)) x v = -iteratedFDeriv ℝ q f₁ x v := fun f₁ =>
    iteratedFDeriv_schwartz_neg q f₁ x v
  have hsmul_l : ∀ (a : ℂ) (f₁ : 𝓢(E8, ℂ)),
      iteratedFDeriv ℝ q (a • f₁ : 𝓢(E8, ℂ)) x v = a * iteratedFDeriv ℝ q f₁ x v := fun a f₁ =>
    iteratedFDeriv_schwartz_smul q a f₁ x v
  have hFeq : (fun w => iteratedFDeriv ℝ q (F w) x v) = fun w =>
      iteratedFDeriv ℝ q (F_rem w) x v +
        (-iteratedFDeriv ℝ q (mkUB w) x v + I * iteratedFDeriv ℝ q (mkUL w) x v +
          iteratedFDeriv ℝ q (mkUT w) x v) := by
    ext w
    have h1 : F w = F_rem w + (-mkUB w + (I : ℂ) • mkUL w + mkUT w) := by
      simp [F_rem]
    rw [h1, hlin, hlin, hlin, hneg_l, hsmul_l]
  rw [hFeq]
  exact hd_rem.add ((hdUB.neg.add ((differentiableAt_const _).mul hdUL)).add hdUT)

/-- Identity theorem on an open rectangle `Ioo a b ×ℂ Ioo y₁ y₂`: if `f, g` are holomorphic on the
rectangle and agree on a nonempty open sub-rectangle contained inside it, they agree everywhere on
the rectangle. -/
private lemma eqOn_of_differentiableOn_reProdIm {a b y₁ y₂ a' b' y₁' y₂' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hy₁ : y₁ ≤ y₁') (hy₂ : y₂' ≤ y₂)
    (ha'b' : a' < b') (hy₁'y₂' : y₁' < y₂')
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂))
    (hg : DifferentiableOn ℂ g (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂))
    (heq : Set.EqOn f g (Set.Ioo a' b' ×ℂ Set.Ioo y₁' y₂')) :
    Set.EqOn f g (Set.Ioo a b ×ℂ Set.Ioo y₁ y₂) := by
  let Ω : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo y₁ y₂
  let U : Set ℂ := Set.Ioo a' b' ×ℂ Set.Ioo y₁' y₂'
  have hΩ_open : IsOpen Ω := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hΩ_conn : IsPreconnected Ω :=
    (((convex_Ioo a b).linear_preimage Complex.reLm).inter
      ((convex_Ioo y₁ y₂).linear_preimage Complex.imLm)).isPreconnected
  let w₀ : ℂ := (((a' + b') / 2 : ℝ) : ℂ) + (((y₁' + y₂') / 2 : ℝ) : ℂ) * I
  have hw₀_U : w₀ ∈ U := ⟨⟨by simp [w₀]; linarith, by simp [w₀]; linarith⟩,
    ⟨by simp [w₀]; linarith, by simp [w₀]; linarith⟩⟩
  have hw₀_Ω : w₀ ∈ Ω := ⟨⟨lt_of_le_of_lt ha hw₀_U.1.1, lt_of_lt_of_le hw₀_U.1.2 hb⟩,
    ⟨lt_of_le_of_lt hy₁ hw₀_U.2.1, lt_of_lt_of_le hw₀_U.2.2 hy₂⟩⟩
  have hev : f =ᶠ[𝓝 w₀] g := Filter.eventually_of_mem (hU_open.mem_nhds hw₀_U) heq
  exact (hf.analyticOnNhd hΩ_open).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd hΩ_open) hΩ_conn hw₀_Ω hev

/-- Uniform exponential decay of the sector kernel `Φ_s` on the vertical ray `z = i t`
(`t ≥ 2/3`) for `τ` in `1/25 ≤ |Re τ| ≤ 7/8, 7/10 ≤ Im τ ≤ 7/5`. -/
private lemma Sector.exists_bound_lo_phi_on_ray (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1 / 25 ≤ |τ.re| → |τ.re| ≤ 7 / 8 →
      7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ (t : ℝ) (ht : 0 < t), 2 / 3 ≤ t →
        ‖s.phi τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  let K_out : Set ℍ :=
    boxSet (-7 / 8) (-1 / 25) (7 / 10) (7 / 5) ∪
    boxSet (1 / 25) (7 / 8) (7 / 10) (7 / 5)
  have hKout_cpt : IsCompact K_out :=
    (isCompact_boxSet (by norm_num)).union (isCompact_boxSet (by norm_num))
  obtain ⟨c_out, hc_out, hD_out⟩ := exists_denom_bounds_compact_tau hKout_cpt
    (fun τ hτ => by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1])
    (a₂ := 0) (b₂ := 0) (y₂ := 2 / 3) (by norm_num)
    (fun τ hτ z ha hb _ γ heq => by
      have hne_int : ∀ m : ℤ, τ.re ≠ m := fun m hm => by
        rcases hτ with hτ | hτ
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 0 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (0 : ℤ) := by exact_mod_cast this.2
          omega
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (0 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
          omega
      have hτ_im : 1 / 2 < τ.im := by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1]
      have h0 : (γ • τ).re = 0 := by rw [← heq]; linarith
      exact sl2z_re_ne_int_of_im_gt_half hτ_im hne_int γ 0 (by simpa using h0))
  obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 7 / 8) (by norm_num) hc_out
  refine ⟨C, hC, fun τ hre1 hre2 hτ1 hτ2 t ht ht23 => ?_⟩
  have hmem : τ ∈ K_out := by
    have hle := abs_le.mp hre2
    rcases le_or_gt 0 τ.re with h0 | h0
    · right; rw [abs_of_nonneg h0] at hre1; exact ⟨hre1, hle.2, hτ1, hτ2⟩
    · left; rw [abs_of_neg h0] at hre1; exact ⟨by linarith [hle.1], by linarith, hτ1, hτ2⟩
  have hbd := hK τ (imPt t ht) (by linarith) (by simp only [imPt_im]; linarith) hre2
    (hD_out τ hmem (imPt t ht) (by simp) (by simp) (by simp only [imPt_im]; exact ht23))
  simp only [imPt_im] at hbd
  cases s
  · exact hbd.2.2.1
  · exact hbd.2.2.2.2.2

/-- Sector-uniform bound on `Im w = 1, Re w ∈ [-1, 1]` for `|Re τ| ≤ 1/2, Im τ ≥ 11/10`. -/
private lemma Sector.exists_bound_on_line_one (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        let w : ℍ := ⟨(x : ℂ) + I, by simp⟩
        ‖s.g3A τ w‖ ≤ C ∧ ‖s.g3B τ w‖ ≤ C ∧ ‖s.g3 τ w‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := CKMRVDimEightKernels.exists_bound_on_line_one
  refine ⟨2 * C, by positivity, fun τ hre hτ x hx1 hx2 => ?_⟩
  let w : ℍ := ⟨(x : ℂ) + I, by simp⟩
  have h := hbd τ hre hτ x hx1 hx2
  have hw2 : ‖(w : ℂ)‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hwr : (w : ℂ).re = x := by simp [w]
    have hwi : (w : ℂ).im = 1 := by simp [w]
    rw [hwr, hwi]; nlinarith
  have hsign1 : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  have hA : ‖s.Aker τ (ModularGroup.S • w)‖ ≤ C := by
    cases s
    · exact h.1
    · exact h.2.2.2.1
  have hg3A : ‖s.g3A τ w‖ ≤ 2 * C := by
    unfold Sector.g3A
    rw [norm_mul, norm_mul, hsign1, one_mul, norm_pow]
    nlinarith [norm_nonneg (s.Aker τ (ModularGroup.S • w))]
  cases s
  · exact ⟨hg3A, h.2.2.2.2.2.2.2.2.1.trans (by linarith),
      h.2.2.2.2.2.2.1.trans (by linarith)⟩
  · exact ⟨hg3A, h.2.2.2.2.2.2.2.2.2.trans (by linarith),
      h.2.2.2.2.2.2.2.1.trans (by linarith)⟩

/-- Sector-uniform bound on `Im w = 3/2, Re w ∈ [-1, 1]` for `|Re τ| ≤ 1, 7/10 ≤ Im τ ≤ 7/5`. -/
private lemma Sector.exists_bound_on_line_three_halves (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        let w : ℍ := ⟨(x : ℂ) + (3 / 2 : ℝ) * I, by simp⟩
        ‖s.g3 τ w‖ ≤ C ∧ ‖s.g3B τ w‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := CKMRVDimEightKernels.exists_bound_on_line_three_halves
  refine ⟨C, hC, fun τ hre hτ1 hτ2 x hx1 hx2 => ?_⟩
  have h := hbd τ hre hτ1 hτ2 x hx1 hx2
  cases s
  · exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- Sector-uniform bound on the vertical ray `z = i t` (`t ≥ 1, i t ≠ τ`) for
`|Re τ| ≤ 1/2, Im τ ≥ 11/10`. -/
private lemma Sector.exists_bound_hi_on_ray (s : Sector) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 ≤ t → imPt t ht ≠ τ →
        ‖s.Aker τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖s.Bker τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) ∧
        ‖s.phi τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC, hbd⟩ := CKMRVDimEightKernels.exists_bound_hi_on_ray
  refine ⟨C, hC, fun τ hre hτ t ht ht1 hne => ?_⟩
  have h := hbd τ hre hτ t ht ht1 hne
  cases s
  · exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end UpperHalfStripFamily

/-! ### Section 4B: the `hi` Schwartz families on `{Im τ ≥ 11/10}` -/

section HiFamily

/-- Which of the three kernels `A`, `B`, `Φ = A + πiτB` of a sector is meant. -/
private inductive Part
  | A
  | B
  | F
  deriving DecidableEq

/-- The `z`-kernel of part `p` of sector `s`. -/
private def Sector.kerP (s : Sector) : Part → ℍ → ℍ → ℂ
  | .A => s.Aker
  | .B => s.Bker
  | .F => s.phi

/-- The `S`-transformed kernel of part `p` of sector `s`. -/
private def Sector.g3P (s : Sector) : Part → ℍ → ℍ → ℂ
  | .A => s.g3A
  | .B => s.g3B
  | .F => s.g3

private lemma Sector.g3P_def (s : Sector) (p : Part) (τ z : ℍ) :
    s.g3P p τ z = s.sign * (z : ℂ) ^ 2 * s.kerP p τ (ModularGroup.S • z) := by
  cases p
  · rfl
  · exact s.g3B_def τ z
  · exact s.g3_def τ z

private lemma Sector.g3P_second_diff (s : Sector) (p : Part) (τ w : ℍ) :
    s.g3P p τ ((1 : ℝ) +ᵥ w) + s.g3P p τ ((-1 : ℝ) +ᵥ w) - 2 * s.g3P p τ w =
      2 * s.kerP p τ w := by
  cases p
  · exact s.g3A_second_diff τ w
  · exact s.g3B_second_diff τ w
  · exact s.g3_second_diff τ w

private lemma Sector.differentiableAt_kerP_z (s : Sector) (p : Part) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.kerP p τ (ofComplex w)) (z : ℂ) := by
  have h := s.differentiableAt_kernels_z hdisj
  cases p
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private lemma Sector.differentiableAt_kerP_tau (s : Sector) (p : Part) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.kerP p (ofComplex w) z) (τ : ℂ) := by
  have h := s.differentiableAt_kernels_tau hdisj
  cases p
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- For `Im τ ≥ 1`, every `SL(2, ℤ)`-orbit point of `τ` with imaginary part `> 1` has the same
imaginary part as `τ`. -/
private lemma im_smul_eq_of_one_lt {τ : ℍ} (hτ : 1 ≤ τ.im) (γ : SL(2, ℤ))
    (h : 1 < (γ • τ).im) : (γ • τ).im = τ.im := by
  obtain ⟨hDpos, -, him⟩ := sl2z_re_im_eq γ τ
  rw [him] at h ⊢
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  have hτpos := τ.im_pos
  rcases eq_or_ne (γ 1 0) 0 with hc | hc
  · have hd1 : γ 0 0 * γ 1 1 = 1 := by rw [hc] at hdet; simpa using hdet
    have hd : γ 1 1 = 1 ∨ γ 1 1 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' hd1 |>.elim
      (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    have hD : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 = (1 : ℝ) := by
      rcases hd with hd | hd <;> simp [hc, hd]
    simp only [hD, div_one]
  · exfalso
    have hc1 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by
        have := Int.one_le_abs hc
        nlinarith [sq_abs (γ 1 0), abs_nonneg (γ 1 0)]
      exact_mod_cast this
    have hDge : τ.im ^ 2 ≤ ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
      nlinarith [sq_nonneg (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)), sq_nonneg τ.im]
    rw [lt_div_iff₀ hDpos] at h
    nlinarith

/-- A point `i t` with `t > 1`, `t ≠ Im τ` is orbit-disjoint from `τ` when `Im τ ≥ 1`. -/
private lemma imPt_orbit_disjoint_of_ne {τ : ℍ} (hτ : 1 ≤ τ.im) {t : ℝ} (ht : 0 < t) (ht1 : 1 < t)
    (hne : t ≠ τ.im) (γ : SL(2, ℤ)) : imPt t ht ≠ γ • τ := by
  intro heq
  have h1 : (γ • τ).im = t := by rw [← heq]; simp [imPt]
  exact hne (h1 ▸ im_smul_eq_of_one_lt hτ γ (h1 ▸ ht1))

/-- A point `i t` with `t > 1` is orbit-disjoint from `τ` when `Im τ ≥ 1` and `Re τ ∉ ℤ`. -/
private lemma imPt_orbit_disjoint_of_re {τ : ℍ} (hτ : 1 ≤ τ.im) (hre : ∀ m : ℤ, τ.re ≠ m)
    {t : ℝ} (ht : 0 < t) (ht1 : 1 < t) (γ : SL(2, ℤ)) : imPt t ht ≠ γ • τ := by
  intro heq
  have h1 : (γ • τ).im = t := by rw [← heq]; simp [imPt]
  have hγ : (γ • τ).im = τ.im := im_smul_eq_of_one_lt hτ γ (h1 ▸ ht1)
  obtain ⟨hDpos, hre_eq, him⟩ := sl2z_re_im_eq γ τ
  rw [him] at hγ
  have hD1 : ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 = (1 : ℝ) := by
    have h2 := (div_eq_iff hDpos.ne').mp hγ
    have h3 : τ.im * 1 = τ.im * (((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 +
        ((γ 1 0 : ℤ) * τ.im) ^ 2) := by linarith
    exact (mul_left_cancel₀ τ.im_pos.ne' h3).symm
  have hc : (γ 1 0 : ℝ) = 0 := by
    by_contra hc
    have hc1 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have hc' : γ 1 0 ≠ 0 := fun h => hc (by simp [h])
      have : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by
        have := Int.one_le_abs hc'
        nlinarith [sq_abs (γ 1 0), abs_nonneg (γ 1 0)]
      exact_mod_cast this
    nlinarith [sq_nonneg (((γ 1 0 : ℤ) : ℝ) * τ.re + (γ 1 1 : ℤ)), τ.im_pos]
  have hre0 : (γ • τ).re = 0 := by rw [← heq]; simp [imPt]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
  have hcZ : γ 1 0 = 0 := by exact_mod_cast hc
  have hd1 : γ 0 0 * γ 1 1 = 1 := by rw [hcZ] at hdet; simpa using hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd1 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · rw [hre_eq] at hre0
    simp only [hc, ha, hd, zero_mul, zero_add, Int.cast_one, one_mul, mul_one] at hre0
    apply hre (-(γ 0 1)); push_cast; nlinarith
  · rw [hre_eq] at hre0
    simp only [hc, ha, hd, zero_mul, zero_add, Int.cast_neg, Int.cast_one] at hre0
    apply hre (γ 0 1); field_simp at hre0; linarith

/-- On the line `Im w = 1`, `S • w` is orbit-disjoint from every `τ` with `Im τ ≥ 11/10`. -/
private lemma S_line_one_orbit_disjoint {τ w : ℍ} (hτ : 11 / 10 ≤ τ.im) (hw : w.im = 1)
    (γ : SL(2, ℤ)) : ModularGroup.S • w ≠ γ • τ := by
  intro heq
  have hw' : w = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  exact orbit_disjoint_of_im_between_hi hτ (by rw [hw]; norm_num) (by rw [hw]; norm_num) _ hw'

private lemma S_ofComplex_eq' {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    ModularGroup.S • ofComplex w = ofComplex (-w)⁻¹ := by
  have hw_ne : w ≠ 0 := fun h => by
    have : 0 < w.im := hw; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hneg : (-w)⁻¹ ∈ upperHalfPlaneSet := by
    change 0 < (-w)⁻¹.im
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos hw (Complex.normSq_pos.mpr (neg_ne_zero.mpr hw_ne))
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hneg]
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

/-- `z ↦ kerP τ (S • z)` is complex differentiable at `z` when `S • z` is orbit-disjoint. -/
private lemma Sector.differentiableAt_kerP_S_z (s : Sector) (p : Part) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.kerP p τ (ModularGroup.S • ofComplex w)) (z : ℂ) := by
  have hw : (z : ℂ) ∈ upperHalfPlaneSet := z.im_pos
  have hw_ne : (z : ℂ) ≠ 0 := z.ne_zero
  have hev : (fun u => s.kerP p τ (ModularGroup.S • ofComplex u)) =ᶠ[𝓝 (z : ℂ)]
      ((fun u => s.kerP p τ (ofComplex u)) ∘ fun u : ℂ => (-u)⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    simp only [Function.comp_apply, S_ofComplex_eq' hu]
  have hSz : (((ModularGroup.S • z : ℍ)) : ℂ) = (-(z : ℂ))⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
  have h1 : DifferentiableAt ℂ (fun u => s.kerP p τ (ofComplex u)) (-(z : ℂ))⁻¹ :=
    hSz ▸ s.differentiableAt_kerP_z p hdisj
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (-u)⁻¹) (z : ℂ) :=
    (differentiableAt_id.neg).inv (neg_ne_zero.mpr hw_ne)
  exact (h1.comp (z : ℂ) h2).congr_of_eventuallyEq hev

/-- `τ ↦ kerP τ (S • z)` is complex differentiable at `τ` when `S • z` is orbit-disjoint. -/
private lemma Sector.differentiableAt_kerP_S_tau (s : Sector) (p : Part) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.kerP p (ofComplex w) (ModularGroup.S • z)) (τ : ℂ) :=
  s.differentiableAt_kerP_tau p hdisj

/-- A function continuous on `Ioi a` minus one point is a.e.-strongly measurable on `Ioi a`. -/
private lemma aestronglyMeasurable_Ioi_of_continuousOn_diff {f : ℝ → ℂ} {a t₀ : ℝ}
    (h : ContinuousOn f (Set.Ioi a \ {t₀})) :
    AEStronglyMeasurable f (volume.restrict (Set.Ioi a)) := by
  have hae : (Set.Ioi a \ {t₀} : Set ℝ) =ᵐ[volume] Set.Ioi a :=
    sdiff_null_ae_eq_self (Real.volume_singleton)
  rw [← Measure.restrict_congr_set hae]
  exact h.aestronglyMeasurable (measurableSet_Ioi.diff (measurableSet_singleton _))

private lemma ofComplex_I_mul {u : ℝ} (hu : 0 < u) : ofComplex (I * (u : ℂ)) = imPt u hu :=
  UpperHalfPlane.ext (by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hu)]; rfl)

private lemma ofComplex_line {x y : ℝ} (hy : 0 < y) :
    ofComplex ((x : ℂ) + (y : ℂ) * I) = ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ :=
  UpperHalfPlane.ext (by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)])

/-- `z ↦ g3P τ z` is complex differentiable at `z` when `S • z` is orbit-disjoint. -/
private lemma Sector.differentiableAt_g3P_z (s : Sector) (p : Part) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.g3P p τ (ofComplex w)) (z : ℂ) := by
  have hw : (z : ℂ) ∈ upperHalfPlaneSet := z.im_pos
  have hev : (fun w => s.g3P p τ (ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      (fun w => s.sign * w ^ 2 * s.kerP p τ (ModularGroup.S • ofComplex w)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    rw [s.g3P_def, UpperHalfPlane.ofComplex_apply_of_im_pos hu]
  exact (((differentiableAt_const _).mul (differentiableAt_id.pow 2)).mul
    (s.differentiableAt_kerP_S_z p hdisj)).congr_of_eventuallyEq hev

/-- `τ ↦ g3P τ z` is complex differentiable at `τ` when `S • z` is orbit-disjoint. -/
private lemma Sector.differentiableAt_g3P_tau (s : Sector) (p : Part) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => s.g3P p (ofComplex w) z) (τ : ℂ) := by
  simp only [s.g3P_def]
  exact (differentiableAt_const _).mul (s.differentiableAt_kerP_S_tau p hdisj)

/-- `kerP` version of `Sector.exists_bound_hi_on_ray`. -/
private lemma Sector.exists_bound_hi_on_ray_P (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 ≤ t → imPt t ht ≠ τ →
        ‖s.kerP p τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC, h⟩ := s.exists_bound_hi_on_ray
  refine ⟨C, hC, fun τ hre him t ht ht1 hne => ?_⟩
  have h' := h τ hre him t ht ht1 hne
  cases p
  · exact h'.1
  · exact h'.2.1
  · exact h'.2.2

/-- `g3P` version of `Sector.exists_bound_on_line_one`. -/
private lemma Sector.exists_bound_on_line_one_P (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖s.g3P p τ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := s.exists_bound_on_line_one
  refine ⟨C, hC, fun τ hre him x hx1 hx2 => ?_⟩
  have h' := h τ hre him x hx1 hx2
  rw [ofComplex_line one_pos]
  have hw : (⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩ : ℍ) = ⟨(x : ℂ) + I, by simp⟩ :=
    UpperHalfPlane.ext (by simp)
  rw [hw]
  cases p
  · exact h'.1
  · exact h'.2.1
  · exact h'.2.2

private lemma orbit_disjoint_vadd_int {τ z : ℍ} (h : ∀ γ : SL(2, ℤ), z ≠ γ • τ) (n : ℤ)
    (γ : SL(2, ℤ)) : z ≠ γ • ((n : ℝ) +ᵥ τ) := by
  rw [← UpperHalfPlane.modular_T_zpow_smul, ← mul_smul]; exact h _

private lemma Sector.kerP_vadd_one (s : Sector) {p : Part} (hp : p ≠ .F) {τ z : ℍ}
    (h : ∀ γ : SL(2, ℤ), z ≠ γ • τ) : s.kerP p ((1 : ℝ) +ᵥ τ) z = s.kerP p τ z := by
  cases p
  · exact s.Aker_tau_vadd_one τ z h
  · exact s.Bker_tau_vadd_one τ z
  · exact absurd rfl hp

/-- The `A`- and `B`-kernels are `1`-periodic in `τ` off the orbit. -/
private lemma Sector.kerP_vadd_int (s : Sector) {p : Part} (hp : p ≠ .F) {τ z : ℍ}
    (h : ∀ γ : SL(2, ℤ), z ≠ γ • τ) (n : ℤ) : s.kerP p ((n : ℝ) +ᵥ τ) z = s.kerP p τ z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : ((((k : ℤ) + 1 : ℤ)) : ℝ) +ᵥ τ = (1 : ℝ) +ᵥ ((((k : ℤ) : ℝ)) +ᵥ τ) := by
      rw [vadd_vadd]; congr 1; push_cast; ring
    rw [e, s.kerP_vadd_one hp (orbit_disjoint_vadd_int h (k : ℤ)), ih]
  | pred k ih =>
    have e : (((-(k : ℤ) : ℤ)) : ℝ) +ᵥ τ =
        (1 : ℝ) +ᵥ ((((-(k : ℤ) - 1 : ℤ)) : ℝ) +ᵥ τ) := by
      rw [vadd_vadd]; congr 1; push_cast; ring
    rw [← s.kerP_vadd_one hp (orbit_disjoint_vadd_int h (-(k : ℤ) - 1)), ← e, ih]

/-- Reduction of `τ` to the strip `|Re| ≤ 1/2` by an integer translation. -/
private lemma exists_reduce_strip (τ : ℍ) :
    ∃ n : ℤ, |(((-n : ℤ) : ℝ) +ᵥ τ).re| ≤ 1 / 2 ∧ (((-n : ℤ) : ℝ) +ᵥ τ).im = τ.im ∧
      τ = (n : ℝ) +ᵥ (((-n : ℤ) : ℝ) +ᵥ τ) := by
  refine ⟨round τ.re, ?_, by simp, ?_⟩
  · have h := abs_sub_round τ.re
    simp only [UpperHalfPlane.vadd_re, Int.cast_neg]
    rwa [neg_add_eq_sub]
  · rw [vadd_vadd]; simp

private lemma Sector.kerP_eq_reduce (s : Sector) {p : Part} (hp : p ≠ .F) {τ z : ℍ} (n : ℤ)
    (h : ∀ γ : SL(2, ℤ), z ≠ γ • τ) (hτ : τ = (n : ℝ) +ᵥ (((-n : ℤ) : ℝ) +ᵥ τ)) :
    s.kerP p τ z = s.kerP p (((-n : ℤ) : ℝ) +ᵥ τ) z := by
  conv_lhs => rw [hτ]
  exact s.kerP_vadd_int hp (orbit_disjoint_vadd_int h (-n)) n

/-- Ray bound for the `A`/`B` kernels for every `τ` with `Im τ ≥ 11/10` (any `Re τ`). -/
private lemma Sector.exists_bound_hi_on_ray_AB (s : Sector) {p : Part} (hp : p ≠ .F) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → (∀ γ : SL(2, ℤ), imPt t ht ≠ γ • τ) →
        ‖s.kerP p τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨C, hC, h⟩ := s.exists_bound_hi_on_ray_P p
  refine ⟨C, hC, fun τ him t ht ht1 hz => ?_⟩
  obtain ⟨n, hre, him', hτ⟩ := exists_reduce_strip τ
  rw [s.kerP_eq_reduce hp n hz hτ]
  exact h _ hre (him' ▸ him) t ht ht1.le
    (by simpa using orbit_disjoint_vadd_int hz (-n) 1)

/-- Line bound for the `A`/`B` parts for every `τ` with `Im τ ≥ 11/10` (any `Re τ`). -/
private lemma Sector.exists_bound_on_line_one_AB (s : Sector) {p : Part} (hp : p ≠ .F) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖s.g3P p τ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := s.exists_bound_on_line_one_P p
  refine ⟨C, hC, fun τ him x hx1 hx2 => ?_⟩
  obtain ⟨n, hre, him', hτ⟩ := exists_reduce_strip τ
  have h' := h _ hre (him' ▸ him) x hx1 hx2
  rw [ofComplex_line one_pos] at h' ⊢
  rw [s.g3P_def] at h' ⊢
  rwa [s.kerP_eq_reduce hp n (S_line_one_orbit_disjoint him (by simp)) hτ]

/-- Measurability of a kernel along the vertical ray `i u`, `u > 1`, for `Im τ ≥ 11/10`. -/
private lemma Sector.aestronglyMeasurable_kerP_ray (s : Sector) (p : Part) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) :
    AEStronglyMeasurable (fun u : ℝ => s.kerP p τ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi 1)) := by
  refine aestronglyMeasurable_Ioi_of_continuousOn_diff (t₀ := τ.im) fun u hu => ?_
  have hu1 : 1 < u := hu.1
  have hne : u ≠ τ.im := hu.2
  have hd := s.differentiableAt_kerP_z p
    (imPt_orbit_disjoint_of_ne (by linarith) (by linarith : (0 : ℝ) < u) hu1 hne)
  simp only [CKMRVContourTools.coe_imPt] at hd
  exact (hd.continuousAt.comp_of_eq
    (continuous_const.mul Complex.continuous_ofReal).continuousAt rfl).continuousWithinAt

/-- Measurability of `g3P` along the line `Im w = 1`, for `Im τ ≥ 11/10`. -/
private lemma Sector.aestronglyMeasurable_g3P_line_one (s : Sector) (p : Part) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) :
    AEStronglyMeasurable (fun x : ℝ => s.g3P p τ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)) := by
  refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun x => ?_)
  let z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hd := s.differentiableAt_g3P_z p (τ := τ) (z := z)
    (S_line_one_orbit_disjoint him (by simp [z]))
  exact hd.continuousAt.comp_of_eq
    ((Complex.continuous_ofReal.add continuous_const).continuousAt) rfl

/-- The `hi` rectangular Schwartz function at height `Y = 1` of the `A`/`B` part, for every `τ`
with `Im τ ≥ 11/10`. -/
private lemma Sector.exists_schwartz_hi (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) :
    ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectVal s 1 (s.kerP p τ) (s.g3P p τ) (‖x‖ ^ 2)) ∧
      Radial f := by
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_hi_on_ray_AB hp
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have hmin : min (1 : ℝ)⁻¹ 1 = 1 := by norm_num
  have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ τ.im :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  obtain ⟨f, hf, hrad, -⟩ := exists_schwartzMap_Trect s (Y := 1) (C := max C₁ C₂) one_pos
    (le_max_of_le_left hC₁.le) (φ := s.kerP p τ) (g3 := s.g3P p τ)
    (by rw [hmin]; exact s.aestronglyMeasurable_kerP_ray p him)
    (by
      rw [hmin]
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      refine (h₁ τ him u hu0 hu1
        (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu)).trans ?_
      gcongr; exact le_max_left _ _)
    (s.aestronglyMeasurable_g3P_line_one p him)
    (fun x hx => (h₂ τ him x hx.1 hx.2).trans (le_max_right _ _))
  exact ⟨f, hf, hrad⟩

/-- The `hi` Schwartz family of the `A`/`B` part `p` of sector `s`: the height-`1` rectangular
operator for `Im τ ≥ 11/10`, and `0` elsewhere (and for `p = F`). -/
private def Sector.hiP (s : Sector) (p : Part) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if h : p ≠ .F ∧ 11 / 10 ≤ τ.im then
    (s.exists_schwartz_hi h.1 (τ := ofComplex τ)
      (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [h.2])]; exact h.2)).choose
  else 0

private lemma Sector.hiP_apply (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℂ}
    (him : 11 / 10 ≤ τ.im) (x : E8) :
    s.hiP p τ x =
      TrectVal s 1 (s.kerP p (ofComplex τ)) (s.g3P p (ofComplex τ)) (‖x‖ ^ 2) := by
  unfold Sector.hiP
  split_ifs with h
  · generalize_proofs hh
    exact hh.choose_spec.1 x
  · exact absurd ⟨hp, him⟩ h

private lemma Sector.hiP_radial (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℂ}
    (him : 11 / 10 ≤ τ.im) : Radial (s.hiP p τ) := by
  unfold Sector.hiP
  split_ifs with h
  · generalize_proofs hh
    exact hh.choose_spec.2
  · exact absurd ⟨hp, him⟩ h

/-- The open off-axis `hi` region `Re τ ∉ ℤ, Im τ > 11/10`. -/
private def hiOffAxis : Set ℂ := {w | 11 / 10 < w.im ∧ w.re ∉ Set.range ((↑) : ℤ → ℝ)}

private lemma isOpen_hiOffAxis : IsOpen hiOffAxis :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (Real.isClosedEmbedding_intCast.isClosed_range.isOpen_compl.preimage Complex.continuous_re)

/-- Holomorphy of the `hi` family off the integer verticals, at the level of every
`iteratedFDeriv` evaluation. -/
private lemma Sector.differentiableAt_hiP_offAxis (s : Sector) {p : Part} (hp : p ≠ .F)
    {w₀ : ℂ} (hw₀ : w₀ ∈ hiOffAxis) (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.hiP p w) x v) w₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_hiOffAxis w₀ hw₀
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_hi_on_ray_AB hp
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have hmin : min (1 : ℝ)⁻¹ 1 = 1 := by norm_num
  have hreg : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), w ∈ hiOffAxis := fun w hw =>
    hball (by rwa [show 2 * (ε / 2) = ε by ring] at hw)
  have hof_coe : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ((ofComplex w : ℍ) : ℂ) = w := by
    intro w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [(hreg w hw).1])]
  have hτ : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)),
      11 / 10 ≤ (ofComplex w).im ∧ (∀ m : ℤ, (ofComplex w).re ≠ m) := by
    intro w hw
    obtain ⟨h1, h2⟩ := hreg w hw
    have hre : (ofComplex w).re = w.re := by rw [← UpperHalfPlane.coe_re, hof_coe w hw]
    have him : (ofComplex w).im = w.im := by rw [← UpperHalfPlane.coe_im, hof_coe w hw]
    exact ⟨by rw [him]; linarith, fun m hm => h2 ⟨m, by rw [← hre, hm]⟩⟩
  refine differentiableAt_Trect_deriv s (Y := 1) (C := max C₁ C₂) (r := ε / 2) one_pos
    (le_max_of_le_left hC₁.le) (half_pos hε) (w₀ := w₀)
    (φ := fun w => s.kerP p (ofComplex w)) (g3 := fun w => s.g3P p (ofComplex w))
    (F := s.hiP p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ q x v
  · intro w hw y
    exact s.hiP_apply hp (hreg w hw).1.le y
  · intro w hw
    rw [hmin]; exact s.aestronglyMeasurable_kerP_ray p (hτ w hw).1
  · intro u hu w hw
    rw [hmin] at hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    have hd := s.differentiableAt_kerP_tau p (τ := ofComplex w) (z := imPt u hu0)
      (imPt_orbit_disjoint_of_re (by linarith [(hτ w hw).1]) (hτ w hw).2 hu0 hu)
    rw [hof_coe w hw, ofComplex_I_mul hu0] at *
    exact hd.differentiableWithinAt
  · intro w hw u hu
    rw [hmin] at hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    obtain ⟨him, hint⟩ := hτ w hw
    rw [ofComplex_I_mul hu0]
    refine (h₁ _ him u hu0 hu
      (imPt_orbit_disjoint_of_re (by linarith) hint hu0 hu)).trans ?_
    gcongr; exact le_max_left _ _
  · intro w hw
    exact s.aestronglyMeasurable_g3P_line_one p (hτ w hw).1
  · intro y _ w hw
    let z : ℍ := ⟨(y : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
    have hd := s.differentiableAt_g3P_tau p (τ := ofComplex w) (z := z)
      (S_line_one_orbit_disjoint (hτ w hw).1 (by simp [z]))
    rw [hof_coe w hw] at hd
    rw [ofComplex_line one_pos]
    exact hd.differentiableWithinAt
  · intro w hw y hy
    exact (h₂ _ (hτ w hw).1 y hy.1 hy.2).trans (le_max_right _ _)

/-- `TrectVal` at height `1` only sees `φ` a.e. on the ray and `g3` on the line `Im = 1`. -/
private lemma TrectVal_one_congr (s : Sector) {φ φ' g3 g3' : ℍ → ℂ} {t₀ : ℝ} (r2 : ℝ)
    (hφ : ∀ u : ℝ, 1 < u → u ≠ t₀ → φ (ofComplex (I * (u : ℂ))) = φ' (ofComplex (I * (u : ℂ))))
    (hg : ∀ z : ℂ, z.im = 1 → g3 (ofComplex z) = g3' (ofComplex z)) :
    TrectVal s 1 φ g3 r2 = TrectVal s 1 φ' g3' r2 := by
  have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t₀ := by rw [ae_iff]; simp
  have h1 : (∫ u in Set.Ioi (1 : ℝ)⁻¹,
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) =
      ∫ u in Set.Ioi (1 : ℝ)⁻¹,
      ((u : ℂ) ^ 4)⁻¹ * φ' (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hae] with u hu hu1
    rw [hφ u (by simpa using hu1) hu]
  have h3 : (∫ t in Set.Ioi (1 : ℝ),
      φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) =
      ∫ t in Set.Ioi (1 : ℝ), φ' (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hae] with u hu hu1
    rw [hφ u hu1 hu]
  have hL : ThorLVal 1 g3 r2 = ThorLVal 1 g3' r2 := by
    unfold ThorLVal
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hg _ (by simp)]
  have hR : ThorRVal 1 g3 r2 = ThorRVal 1 g3' r2 := by
    unfold ThorRVal
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hg _ (by simp)]
  unfold TrectVal TraysVal TvertVal TupVal
  rw [h1, h3, hL, hR]

private lemma ofComplex_add_one {w : ℂ} (hw : 0 < w.im) :
    ofComplex (w + 1) = (1 : ℝ) +ᵥ ofComplex w := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hw),
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  simp [add_comm]

/-- The `hi` `A`/`B` family is `1`-periodic. -/
private lemma Sector.hiP_add_one (s : Sector) {p : Part} (hp : p ≠ .F) {w : ℂ}
    (him : 11 / 10 ≤ w.im) : s.hiP p (w + 1) = s.hiP p w := by
  have hw0 : 0 < w.im := by linarith
  have hτim : 11 / 10 ≤ (ofComplex w).im := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw0]; exact him
  ext x
  rw [s.hiP_apply hp (by simpa using him), s.hiP_apply hp him, ofComplex_add_one hw0]
  refine TrectVal_one_congr s (t₀ := (ofComplex w).im) _ (fun u hu hne => ?_) (fun z hz => ?_)
  · rw [ofComplex_I_mul (lt_trans one_pos hu)]
    exact s.kerP_vadd_one hp (imPt_orbit_disjoint_of_ne (by linarith) _ hu hne)
  · have hz0 : 0 < z.im := by rw [hz]; exact one_pos
    let zz : ℍ := ⟨z, hz0⟩
    have hzz : ofComplex z = zz := UpperHalfPlane.ofComplex_apply_of_im_pos hz0
    rw [hzz, s.g3P_def, s.g3P_def,
      s.kerP_vadd_one hp (S_line_one_orbit_disjoint hτim (by simp [zz, hz]))]

/-- A kernel along `i u` that is a.e. bounded by `C e^{-πu}` on `Ioi 1` makes both ray
integrands of `TrectVal` integrable. -/
private lemma integrableOn_ray_integrands {φ : ℍ → ℂ} {C r2 : ℝ} (hr2 : 0 ≤ r2)
    (hmeas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (1 : ℝ))))
    (hbd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) :
    IntegrableOn (fun u : ℝ =>
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi 1) volume ∧
    IntegrableOn (fun t : ℝ => φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi 1) volume := by
  have hexp : IntegrableOn (fun u : ℝ => C * Real.exp (-π * u)) (Set.Ioi 1) volume :=
    (exp_neg_integrableOn_Ioi 1 Real.pi_pos).const_mul C
  have hm1 : Measurable fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ := by fun_prop
  have hm2 : Measurable fun u : ℝ => cexp (-π * (r2 : ℂ) / (u : ℂ)) := by fun_prop
  have hm3 : Measurable fun u : ℝ => cexp (-π * (u : ℂ) * (r2 : ℂ)) := by fun_prop
  constructor
  · refine hexp.mono' ?_ ?_
    · exact (hm1.aestronglyMeasurable.mul hmeas).mul hm2.aestronglyMeasurable
    · filter_upwards [hbd, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      have hu1' : (1 : ℝ) < u := hu1
      have hu0 : (0 : ℝ) < u := by linarith
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu0, Complex.norm_exp]
      have h1 : (u ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1'.le)
      have h2 : Real.exp (-π * (r2 : ℂ) / (u : ℂ)).re ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : (-π * (r2 : ℂ) / (u : ℂ)).re = -π * r2 / u := by
          rw [show (-π * (r2 : ℂ) / (u : ℂ)) = ((-π * r2 / u : ℝ) : ℂ) by push_cast; ring]
          exact Complex.ofReal_re _
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hu0.le
      calc (u ^ 4)⁻¹ * ‖φ (ofComplex (I * (u : ℂ)))‖ * Real.exp (-π * (r2 : ℂ) / (u : ℂ)).re
          ≤ 1 * ‖φ (ofComplex (I * (u : ℂ)))‖ * 1 := by gcongr
        _ ≤ C * Real.exp (-π * u) := by linarith
  · refine hexp.mono' ?_ ?_
    · exact hmeas.mul hm3.aestronglyMeasurable
    · filter_upwards [hbd, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      have hu1' : (1 : ℝ) < u := hu1
      rw [norm_mul, Complex.norm_exp]
      have h2 : Real.exp (-π * (u : ℂ) * (r2 : ℂ)).re ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : (-π * (u : ℂ) * (r2 : ℂ)).re = -π * u * r2 := by
          rw [show (-π * (u : ℂ) * (r2 : ℂ)) = ((-π * u * r2 : ℝ) : ℂ) by push_cast; ring]
          exact Complex.ofReal_re _
        rw [this]
        have : 0 ≤ π * u * r2 := by positivity
        linarith
      calc ‖φ (ofComplex (I * (u : ℂ)))‖ * Real.exp (-π * (u : ℂ) * (r2 : ℂ)).re
          ≤ ‖φ (ofComplex (I * (u : ℂ)))‖ * 1 := by gcongr
        _ ≤ C * Real.exp (-π * u) := by linarith

private lemma Sector.exists_tendsto_kerP_at_self (s : Sector) (p : Part) {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.kerP p τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
  cases p
  · exact s.exists_tendsto_Aker_at_self h4 h6
  · exact s.exists_tendsto_Bker_at_self h4 h6
  · exact s.exists_tendsto_phi_at_self h4 h6

/-- The open centre rectangle `|Re w| < 2/5, Im w > 10/11`. -/
private def centerHi : Set ℂ := {w | |w.re| < 2 / 5 ∧ 10 / 11 < w.im}

private lemma isOpen_centerHi : IsOpen centerHi :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private lemma Sector.differentiableAt_kerP_centerHi (s : Sector) (p : Part) {τ : ℍ}
    (hre : |τ.re| ≤ 2 / 25) (him : 11 / 10 ≤ τ.im) {z : ℂ} (hz : z ∈ centerHi)
    (hne : z ≠ (τ : ℂ)) : DifferentiableAt ℂ (fun w => s.kerP p τ (ofComplex w)) z := by
  have hz0 : 0 < z.im := by linarith [hz.2]
  let zz : ℍ := ⟨z, hz0⟩
  have hd := s.differentiableAt_kerP_z p (τ := τ) (z := zz) fun γ heq =>
    hne (by
      have := orbit_in_center_rect_hi hre him (w := zz) hz.1 hz.2 heq
      rw [← this])
  exact hd

private lemma box_sub_centerHi {y₁ y₂ : ℝ} (hy₁ : 10 / 11 < y₁) :
    Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc y₁ y₂ ⊆ centerHi := by
  rintro w ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
  refine ⟨?_, by linarith⟩
  rw [abs_lt]; constructor <;> linarith

/-- On the centre strip, the left detours of `Tvert` and `Tup` do not change their values. -/
private lemma Sector.detour_eq_of_center (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (hre : |τ.re| ≤ 2 / 25) (him : 11 / 10 ≤ τ.im) {Ytop : ℝ} (hYtop : τ.im < Ytop)
    {r2 : ℝ} (hr2 : 0 ≤ r2) :
    TvertDetourVal s 1 Ytop (s.kerP p τ) r2 = TvertVal s 1 (s.kerP p τ) r2 ∧
      TupDetourVal 1 Ytop (s.kerP p τ) r2 = TupVal 1 (s.kerP p τ) r2 := by
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_hi_on_ray_AB hp
  have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ τ.im :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  obtain ⟨hintV, hintU⟩ := integrableOn_ray_integrands (C := C) hr2
    (s.aestronglyMeasurable_kerP_ray p him) (by
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      exact hbd τ him u hu0 hu1 (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu))
  have hintV' : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi (1 : ℝ)⁻¹) volume := by rwa [inv_one]
  have hlim := s.exists_tendsto_kerP_at_self p (τ := τ)
    (E₄_ne_zero_of_im_gt_one (by linarith)) (E₆_ne_zero_of_im_gt_one (by linarith))
  have hYtop1 : (1 : ℝ)⁻¹ < Ytop := by rw [inv_one]; linarith
  have hre' := abs_le.mp hre
  rcases le_or_gt τ.re 0 with h0 | h0
  · have hs_in : ∀ c ∈ ({(τ : ℂ)} : Finset ℂ), c.re ∈ Set.Ioc (-1 / 3 : ℝ) 0 ∧
        c.im ∈ Set.Ioo (1 : ℝ)⁻¹ Ytop := by
      intro c hc
      rw [Finset.mem_singleton] at hc
      subst hc
      refine ⟨⟨by simp; linarith, by simpa using h0⟩, ⟨by simp; linarith, by simpa using hYtop⟩⟩
    have hdiff : DifferentiableOn ℂ (fun w => s.kerP p τ (ofComplex w))
        (centerHi \ (({(τ : ℂ)} : Finset ℂ) : Set ℂ)) := fun z hz =>
      (s.differentiableAt_kerP_centerHi p hre him hz.1 (by simpa using hz.2)).differentiableWithinAt
    have hlim' : ∀ c ∈ ({(τ : ℂ)} : Finset ℂ),
        ∃ L : ℂ, Tendsto (fun w => s.kerP p τ (ofComplex w)) (𝓝[≠] c) (𝓝 L) := by
      intro c hc; rw [Finset.mem_singleton] at hc; subst hc; exact hlim
    refine ⟨TvertDetourVal_eq_TvertVal s one_pos hYtop1 r2 isOpen_centerHi
      (box_sub_centerHi (by norm_num)) hs_in hdiff hlim' hintV', ?_⟩
    refine TupDetourVal_eq_TupVal (by linarith) r2 isOpen_centerHi
      (box_sub_centerHi (by norm_num)) ?_ hdiff hlim' hintU
    intro c hc
    obtain ⟨h1, h2⟩ := hs_in c hc
    exact ⟨h1, by simpa using h2⟩
  · have hV : IsOpen (centerHi \ {(τ : ℂ)}) := isOpen_centerHi.sdiff isClosed_singleton
    have hsub : ∀ {y₁ y₂ : ℝ}, 10 / 11 < y₁ →
        Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc y₁ y₂ ⊆ centerHi \ {(τ : ℂ)} := by
      intro y₁ y₂ hy w hw
      refine ⟨box_sub_centerHi hy hw, fun h => ?_⟩
      have : w.re = τ.re := by rw [Set.mem_singleton_iff.mp h]; rfl
      linarith [hw.1.2]
    have hdiff : DifferentiableOn ℂ (fun w => s.kerP p τ (ofComplex w))
        ((centerHi \ {(τ : ℂ)}) \ ((∅ : Finset ℂ) : Set ℂ)) := fun z hz =>
      (s.differentiableAt_kerP_centerHi p hre him hz.1.1 hz.1.2).differentiableWithinAt
    refine ⟨TvertDetourVal_eq_TvertVal s one_pos hYtop1 r2 hV (hsub (by norm_num))
      (by simp) hdiff (by simp) hintV', ?_⟩
    exact TupDetourVal_eq_TupVal (by linarith) r2 hV (hsub (by norm_num)) (by simp) hdiff
      (by simp) hintU

/-- On the centre strip the both-detoured operator equals the plain one. -/
private lemma Sector.TrectDetourBothVal_eq (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (hre : |τ.re| ≤ 2 / 25) (him : 11 / 10 ≤ τ.im) {Ytop : ℝ} (hYtop : τ.im < Ytop)
    {r2 : ℝ} (hr2 : 0 ≤ r2) :
    TrectDetourBothVal s 1 Ytop (s.kerP p τ) (s.g3P p τ) r2 =
      TrectVal s 1 (s.kerP p τ) (s.g3P p τ) r2 := by
  obtain ⟨h1, h2⟩ := s.detour_eq_of_center hp hre him hYtop hr2
  unfold TrectDetourBothVal TrectVal TraysVal
  rw [h1, h2]

/-- `kerP` version of `exists_bound_hi_on_detour_and_ray`. -/
private lemma Sector.exists_bound_hi_detour_P (s : Sector) (p : Part) {R : ℝ} (hR : 2 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R →
      (∀ z : ℍ,
        z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∪
            boxSet (-1 / 3) 0 (R + 1) (R + 1) →
          ‖s.kerP p τ z‖ ≤ C) ∧
      (∀ (t : ℝ) (ht : 0 < t), R + 1 ≤ t →
        ‖s.kerP p τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)) := by
  obtain ⟨C, hC, h⟩ := exists_bound_hi_on_detour_and_ray hR
  refine ⟨C, hC, fun τ hre h1 h2 => ?_⟩
  obtain ⟨hz, ht⟩ := h τ hre h1 h2
  cases s <;> cases p
  · exact ⟨fun z hz' => (hz z hz').1, fun t ht' h => (ht t ht' h).1⟩
  · exact ⟨fun z hz' => (hz z hz').2.1, fun t ht' h => (ht t ht' h).2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.1, fun t ht' h => (ht t ht' h).2.2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.2.1, fun t ht' h => (ht t ht' h).2.2.2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.2.2.1, fun t ht' h => (ht t ht' h).2.2.2.2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.2.2.2, fun t ht' h => (ht t ht' h).2.2.2.2.2⟩

private lemma Sector.continuousAt_kerP_comp (s : Sector) (p : Part) {τ : ℍ} {f : ℝ → ℂ} {x : ℝ}
    (hf : ContinuousAt f x) (hz : 0 < (f x).im)
    (hdisj : ∀ γ : SL(2, ℤ), (⟨f x, hz⟩ : ℍ) ≠ γ • τ) :
    ContinuousAt (fun y => s.kerP p τ (ofComplex (f y))) x :=
  (s.differentiableAt_kerP_z p hdisj).continuousAt.comp_of_eq hf rfl

private lemma Sector.differentiableOn_kerP_tau (s : Sector) (p : Part) {z : ℍ} {U : Set ℂ}
    (hU : ∀ w ∈ U, 0 < w.im ∧ ∀ γ : SL(2, ℤ), z ≠ γ • ofComplex w) :
    DifferentiableOn ℂ (fun w => s.kerP p (ofComplex w) z) U := fun w hw => by
  have hd := s.differentiableAt_kerP_tau p (hU w hw).2
  have hc : ((ofComplex w : ℍ) : ℂ) = w := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hU w hw).1]
  rw [hc] at hd
  exact hd.differentiableWithinAt

/-- Orbit-disjointness of the `hi` detour contour from `τ` in the centre strip. -/
private lemma hi_detour_orbit_disjoint {τ : ℍ} (hre : |τ.re| ≤ 2 / 25) (him : 11 / 10 ≤ τ.im)
    {Ytop : ℝ} (hYtop : τ.im < Ytop) (z : ℍ)
    (hz : z.im = 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ Ytop ≤ z.im) (γ : SL(2, ℤ)) :
    z ≠ γ • τ := by
  rcases hz with hz | ⟨hz1, hz2⟩ | hz
  · exact orbit_disjoint_of_im_between_hi him (by rw [hz]; norm_num) (by rw [hz]; norm_num) γ
  · intro heq
    have := orbit_in_center_rect_hi hre him (w := z) (by rw [hz1]; norm_num) (by linarith) heq
    have h2 := abs_le.mp hre
    rw [this] at hz1
    linarith [h2.1]
  · intro heq
    have h1 : (γ • τ).im = τ.im := im_smul_eq_of_one_lt (by linarith) γ (by rw [← heq]; linarith)
    rw [← heq] at h1
    linarith

/-- Holomorphy of the `hi` family near the imaginary axis (`|Re τ| < 2/25`), via the left
detour of both rays. -/
private lemma Sector.differentiableAt_hiP_nearAxis (s : Sector) {p : Part} (hp : p ≠ .F)
    {w₀ : ℂ} (hre₀ : |w₀.re| < 2 / 25) (him₀ : 11 / 10 < w₀.im) (q : ℕ) (x : E8)
    (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.hiP p w) x v) w₀ := by
  set R : ℝ := w₀.im + 1 with hR_def
  have hR : 2 ≤ R := by linarith
  let N : Set ℂ := {w | |w.re| < 2 / 25 ∧ 11 / 10 < w.im ∧ w.im < R}
  have hN : IsOpen N :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hN w₀ ⟨hre₀, him₀, by linarith⟩
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_hi_detour_P p hR
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have hreg : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), w ∈ N := fun w hw =>
    hball (by rwa [show 2 * (ε / 2) = ε by ring] at hw)
  have hof_coe : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ((ofComplex w : ℍ) : ℂ) = w := by
    intro w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [(hreg w hw).2.1])]
  have hτ : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)),
      0 < w.im ∧ |(ofComplex w).re| ≤ 2 / 25 ∧ 11 / 10 ≤ (ofComplex w).im ∧
        (ofComplex w).im ≤ R := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    have hre : (ofComplex w).re = w.re := by rw [← UpperHalfPlane.coe_re, hof_coe w hw]
    have him : (ofComplex w).im = w.im := by rw [← UpperHalfPlane.coe_im, hof_coe w hw]
    exact ⟨by linarith, by rw [hre]; linarith, by rw [him]; linarith, by rw [him]; linarith⟩
  have hdisj : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ∀ z : ℍ,
      (z.im = 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ R + 1 ≤ z.im) →
        ∀ γ : SL(2, ℤ), z ≠ γ • ofComplex w := by
    intro w hw z hz γ
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    exact hi_detour_orbit_disjoint h1 h2 (by linarith) z hz γ
  have hpos : ∀ {a b : ℝ}, 0 < b → 0 < ((a : ℂ) + (b : ℂ) * I).im := fun hb => by simpa using hb
  -- the three detour pieces and the ray, as points of `ℍ`
  have hbotH : ∀ y : ℝ, ofComplex ((y : ℂ) + I) = ⟨(y : ℂ) + I, by simp⟩ := fun y =>
    UpperHalfPlane.ext (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)])
  have hleftH : ∀ (y : ℝ) (hy : 0 < y),
      ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I) = ⟨(-1 / 3 : ℂ) + (y : ℂ) * I, by simpa using hy⟩ :=
    fun y hy => UpperHalfPlane.ext (by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)])
  have htopH : ∀ y : ℝ, ofComplex ((y : ℂ) + ((R + 1 : ℝ) : ℂ) * I) =
      ⟨(y : ℂ) + ((R + 1 : ℝ) : ℂ) * I, hpos (by linarith)⟩ := fun y =>
    UpperHalfPlane.ext (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hpos (by linarith))])
  have hline : ∀ y : ℝ, (y : ℂ) + I = (y : ℂ) + ((1 : ℝ) : ℂ) * I := fun y => by simp
  refine differentiableAt_TrectDetourBoth_one_deriv s (Ytop := R + 1) (C := max C₁ C₂)
    (r := ε / 2) (by linarith) (le_max_of_le_left hC₁.le) (half_pos hε) (w₀ := w₀)
    (φ := fun w => s.kerP p (ofComplex w)) (g3 := fun w => s.g3P p (ofComplex w))
    (F := s.hiP p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q x v
  · intro w hw y
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    rw [s.hiP_apply hp (hreg w hw).2.1.le y]
    exact (s.TrectDetourBothVal_eq hp h1 h2 (by linarith) (by positivity)).symm
  · intro w hw
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    exact s.continuousAt_kerP_comp p (f := fun y : ℝ => (y : ℂ) + I)
      (by fun_prop : Continuous fun y : ℝ => (y : ℂ) + I).continuousAt (by simp)
      (hdisj w hw _ (Or.inl (by simp)))
  · intro y _
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inl (by rw [hbotH]; simp))⟩
  · intro w hw y hy
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    refine ((h₁ _ h1 h2 h3).1 _ ?_).trans (le_max_left _ _)
    rw [hbotH]
    left; left
    exact ⟨by simp; linarith [hy.1], by simpa using hy.2, by simp, by simp⟩
  · intro w hw
    refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioc
    have hy1 : 1 < y := hy.1
    exact (s.continuousAt_kerP_comp p (f := fun y : ℝ => (-1 / 3 : ℂ) + (y : ℂ) * I)
      (by fun_prop : Continuous fun y : ℝ => (-1 / 3 : ℂ) + (y : ℂ) * I).continuousAt
      (by simp; linarith)
      (hdisj w hw _ (Or.inr (Or.inl ⟨by simp, by simp; linarith⟩)))).continuousWithinAt
  · intro y hy
    have hy1 : 1 < y := hy.1
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inl ?_))⟩
    rw [hleftH y (by linarith)]
    exact ⟨by simp, by simp; linarith⟩
  · intro w hw y hy
    have hy1 : 1 < y := hy.1
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    refine ((h₁ _ h1 h2 h3).1 _ ?_).trans (le_max_left _ _)
    rw [hleftH y (by linarith)]
    left; right
    exact ⟨by simp, by simp, by simp; linarith, by simpa using hy.2⟩
  · intro w hw
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    exact s.continuousAt_kerP_comp p (f := fun y : ℝ => (y : ℂ) + ((R + 1 : ℝ) : ℂ) * I)
      (by fun_prop : Continuous fun y : ℝ => (y : ℂ) + ((R + 1 : ℝ) : ℂ) * I).continuousAt
      (hpos (by linarith)) (hdisj w hw _ (Or.inr (Or.inr (by simp))))
  · intro y _
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inr (by rw [htopH]; simp)))⟩
  · intro w hw y hy
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    refine ((h₁ _ h1 h2 h3).1 _ ?_).trans (le_max_left _ _)
    rw [htopH]
    right
    exact ⟨by simp; linarith [hy.1], by simpa using hy.2, by simp, by simp⟩
  · intro w hw
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu1 : R + 1 < u := hu
    exact (s.continuousAt_kerP_comp p (f := fun u : ℝ => I * (u : ℂ))
      (by fun_prop : Continuous fun u : ℝ => I * (u : ℂ)).continuousAt (by simp; linarith)
      (hdisj w hw _ (Or.inr (Or.inr (by simp; linarith))))).continuousWithinAt
  · intro u hu
    have hu1 : R + 1 < u := hu
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inr ?_))⟩
    rw [ofComplex_I_mul (by linarith)]
    simp [imPt]; linarith
  · intro w hw u hu
    have hu1 : R + 1 < u := hu
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    rw [ofComplex_I_mul (by linarith)]
    refine ((h₁ _ h1 h2 h3).2 u _ hu1.le).trans ?_
    gcongr; exact le_max_left _ _
  · intro w hw
    have h := s.aestronglyMeasurable_g3P_line_one p (hτ w hw).2.2.1
    simp only [Complex.ofReal_one, one_mul] at h
    exact h
  · intro y _ w hw
    have hd := s.differentiableAt_g3P_tau p (τ := ofComplex w) (z := ⟨(y : ℂ) + I, by simp⟩)
      (S_line_one_orbit_disjoint (hτ w hw).2.2.1 (by simp))
    rw [hof_coe w hw] at hd
    rw [hbotH]
    exact hd.differentiableWithinAt
  · intro w hw y hy
    have h := h₂ _ (hτ w hw).2.2.1 y hy.1 hy.2
    simp only [Complex.ofReal_one, one_mul] at h
    exact h.trans (le_max_right _ _)

private lemma Sector.hiP_add_int (s : Sector) {p : Part} (hp : p ≠ .F) {w : ℂ}
    (him : 11 / 10 ≤ w.im) (n : ℤ) : s.hiP p (w + n) = s.hiP p w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : w + (((k : ℤ) + 1 : ℤ) : ℂ) = (w + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [e, s.hiP_add_one hp (by simpa using him), ih]
  | pred k ih =>
    have e : w + ((-(k : ℤ) : ℤ) : ℂ) = (w + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [← ih, e, s.hiP_add_one hp (by simpa using him)]

/-- The `hi` `A`/`B` family is holomorphic on `{Im τ > 11/10}`, at the level of every
`iteratedFDeriv` evaluation. -/
private lemma Sector.differentiableAt_hiP (s : Sector) {p : Part} (hp : p ≠ .F) {w₀ : ℂ}
    (him : 11 / 10 < w₀.im) (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.hiP p w) x v) w₀ := by
  by_cases hoff : w₀.re ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨n, hn⟩ := hoff
    have hev : (fun w => iteratedFDeriv ℝ q (s.hiP p w) x v) =ᶠ[𝓝 w₀]
        (fun w => iteratedFDeriv ℝ q (s.hiP p (w - n)) x v) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him]
        with w hw
      have hw' : 11 / 10 ≤ (w - n).im := by simpa using hw.le
      rw [← s.hiP_add_int hp hw' n, sub_add_cancel]
    have hd := s.differentiableAt_hiP_nearAxis hp (w₀ := w₀ - n)
      (by simp [← hn]) (by simpa using him) q x v
    have h2 : DifferentiableAt ℂ (fun w : ℂ => w - n) w₀ := differentiableAt_id.sub_const _
    exact (DifferentiableAt.comp (g := fun w => iteratedFDeriv ℝ q (s.hiP p w) x v) w₀ hd h2)
      |>.congr_of_eventuallyEq hev
  · exact s.differentiableAt_hiP_offAxis hp ⟨him, hoff⟩ q x v

end HiFamily

/-! ### Section 4C: the `lo` Schwartz family of `Φ` on the box `|Re τ| ≤ 7/8, 7/10 ≤ Im τ ≤ 7/5`

The height-`3/2` rectangular operator of the full kernel `Φ_s = A_s + πiτ B_s`. Off the
imaginary axis (`|Re τ| ≥ 1/25`) it is the plain operator `TrectVal`; near the axis
(`|Re τ| ≤ 2/25`) the vertical ray is detoured to `Re w = -1/3` between heights `2/3` and `3/2`.
On the overlap the two agree, because the only orbit points of `τ` in the detour rectangle are
`τ` and `S • τ`, where `Φ_s(τ, ·)` has removable singularities. -/

section LoFamily

private lemma ofComplex_re_im {τ : ℂ} (h : 0 < τ.im) :
    (ofComplex τ).re = τ.re ∧ (ofComplex τ).im = τ.im := by
  have hc : ((ofComplex τ : ℍ) : ℂ) = τ := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos h]
  exact ⟨by rw [← UpperHalfPlane.coe_re, hc], by rw [← UpperHalfPlane.coe_im, hc]⟩

private lemma S_smul_re_im (τ : ℍ) :
    (ModularGroup.S • τ).re = -τ.re / (τ.re ^ 2 + τ.im ^ 2) ∧
      (ModularGroup.S • τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
  constructor
  · rw [UpperHalfPlane.modular_S_smul]
    change ((-(τ : ℂ))⁻¹).re = _
    rw [Complex.inv_re, Complex.neg_re, Complex.normSq_neg, Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]
  · rw [UpperHalfPlane.modular_S_smul]
    change ((-(τ : ℂ))⁻¹).im = _
    rw [Complex.inv_im, Complex.neg_im, neg_neg, Complex.normSq_neg, Complex.normSq_apply]
    simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq]

/-- `S • τ` lies in the `lo` detour rectangle for `τ` in the central `lo` box. -/
private lemma S_smul_lo_bounds {τ : ℍ} (hre : |τ.re| ≤ 2 / 25) (him1 : 7 / 10 ≤ τ.im)
    (him2 : τ.im ≤ 7 / 5) :
    |(ModularGroup.S • τ).re| ≤ 1 / 5 ∧ 2 / 3 < (ModularGroup.S • τ).im ∧
      (ModularGroup.S • τ).im < 3 / 2 := by
  obtain ⟨hr, hi⟩ := S_smul_re_im τ
  have hden : 0 < τ.re ^ 2 + τ.im ^ 2 := by have := τ.im_pos; positivity
  have hre2 : τ.re ^ 2 ≤ (2 / 25) ^ 2 := by nlinarith [sq_abs τ.re, abs_nonneg τ.re]
  have hab : 0 ≤ |τ.re| := abs_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, abs_div, abs_neg, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [sq_nonneg τ.re]
  · rw [hi, lt_div_iff₀ hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr him1) (sub_nonneg.mpr him2)]
  · rw [hi, div_lt_iff₀ hden]
    nlinarith [mul_nonneg (sub_nonneg.mpr him1) (show (0 : ℝ) ≤ 3 / 2 * τ.im - 1 by linarith)]

/-- Off the imaginary axis the vertical ray carries no orbit point of `τ`. -/
private lemma lo_ray_orbit_disjoint {τ : ℍ} (hre1 : 1 / 25 ≤ |τ.re|) (hre2 : |τ.re| ≤ 7 / 8)
    (him : 7 / 10 ≤ τ.im) {t : ℝ} (ht : 0 < t) (γ : SL(2, ℤ)) : imPt t ht ≠ γ • τ := by
  intro heq
  have hne_int : ∀ m : ℤ, τ.re ≠ m := by
    intro m hm
    rcases le_or_gt 0 τ.re with h0 | h0
    · rw [abs_of_nonneg h0] at hre1 hre2
      have h1 : (0 : ℝ) < m := by rw [← hm]; linarith
      have h2 : (m : ℝ) < 1 := by rw [← hm]; linarith
      have : (0 : ℤ) < m := by exact_mod_cast h1
      have : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    · rw [abs_of_neg h0] at hre1 hre2
      have h1 : (-1 : ℝ) < m := by rw [← hm]; linarith
      have h2 : (m : ℝ) < 0 := by rw [← hm]; linarith
      have : (-1 : ℤ) < m := by exact_mod_cast h1
      have : m < (0 : ℤ) := by exact_mod_cast h2
      omega
  exact sl2z_re_ne_int_of_im_gt_half (by linarith) hne_int γ 0
    (by rw [← heq]; simp [imPt])

/-- The line `Im w = 3/2` is `S`-orbit-disjoint from `τ` for `7/10 ≤ Im τ ≤ 7/5`. -/
private lemma S_line_three_halves_orbit_disjoint {τ w : ℍ} (hτ1 : 7 / 10 ≤ τ.im)
    (hτ2 : τ.im ≤ 7 / 5) (hw : w.im = 3 / 2) (γ : SL(2, ℤ)) :
    ModularGroup.S • w ≠ γ • τ := by
  intro heq
  have h : w = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  exact orbit_disjoint_of_im_gt_ten_sevenths hτ1 hτ2 (by rw [hw]; norm_num) _ h

/-- Orbit-disjointness of the `lo` detour contour from `τ` in the central `lo` box. -/
private lemma lo_detour_orbit_disjoint {τ : ℍ} (hre : |τ.re| ≤ 2 / 25) (him1 : 7 / 10 ≤ τ.im)
    (him2 : τ.im ≤ 7 / 5) (z : ℍ)
    (hz : z.im = 2 / 3 ∨ (z.re = -1 / 3 ∧ 2 / 3 ≤ z.im) ∨ 3 / 2 ≤ z.im) (γ : SL(2, ℤ)) :
    z ≠ γ • τ := by
  rcases hz with hz | ⟨hz1, hz2⟩ | hz
  · exact orbit_disjoint_strip_lo_im_band hre him1 him2 (by rw [hz]; norm_num)
      (by rw [hz]; norm_num) γ
  · intro heq
    have hzre : |z.re| < 2 / 5 := by rw [hz1, abs_lt]; constructor <;> norm_num
    rcases orbit_in_center_rect_lo hre him1 him2 (w := z) hzre (by linarith) heq with h | h
    · have := abs_le.mp hre; rw [h] at hz1; linarith [this.1]
    · have := abs_le.mp (S_smul_lo_bounds hre him1 him2).1; rw [h] at hz1; linarith [this.1]
  · exact orbit_disjoint_of_im_gt_ten_sevenths him1 him2 (by linarith) γ

/-- Uniform exponential decay of every part kernel on the vertical ray `z = i t` (`t ≥ 2/3`)
for `τ` in `1/25 ≤ |Re τ| ≤ 7/8, 7/10 ≤ Im τ ≤ 7/5`. -/
private lemma Sector.exists_bound_lo_kerP_on_ray (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1 / 25 ≤ |τ.re| → |τ.re| ≤ 7 / 8 →
      7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ (t : ℝ) (ht : 0 < t), 2 / 3 ≤ t →
        ‖s.kerP p τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  let K_out : Set ℍ :=
    boxSet (-7 / 8) (-1 / 25) (7 / 10) (7 / 5) ∪
    boxSet (1 / 25) (7 / 8) (7 / 10) (7 / 5)
  have hKout_cpt : IsCompact K_out :=
    (isCompact_boxSet (by norm_num)).union (isCompact_boxSet (by norm_num))
  obtain ⟨c_out, hc_out, hD_out⟩ := exists_denom_bounds_compact_tau hKout_cpt
    (fun τ hτ => by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1])
    (a₂ := 0) (b₂ := 0) (y₂ := 2 / 3) (by norm_num)
    (fun τ hτ z ha hb _ γ heq => by
      have hne_int : ∀ m : ℤ, τ.re ≠ m := fun m hm => by
        rcases hτ with hτ | hτ
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : -(1 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 0 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (-1 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (0 : ℤ) := by exact_mod_cast this.2
          omega
        · have hmR : (m : ℝ) = τ.re := hm.symm
          have : (0 : ℝ) < (m : ℝ) ∧ (m : ℝ) < 1 := ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩
          have h1 : (0 : ℤ) < m := by exact_mod_cast this.1
          have h2 : m < (1 : ℤ) := by exact_mod_cast this.2
          omega
      have hτ_im : 1 / 2 < τ.im := by rcases hτ with hτ | hτ <;> linarith [hτ.2.2.1]
      have h0 : (γ • τ).re = 0 := by rw [← heq]; linarith
      exact sl2z_re_ne_int_of_im_gt_half hτ_im hne_int γ 0 (by simpa using h0))
  obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 7 / 8) (by norm_num) hc_out
  refine ⟨C, hC, fun τ hre1 hre2 hτ1 hτ2 t ht ht23 => ?_⟩
  have hmem : τ ∈ K_out := by
    have hle := abs_le.mp hre2
    rcases le_or_gt 0 τ.re with h0 | h0
    · right; rw [abs_of_nonneg h0] at hre1; exact ⟨hre1, hle.2, hτ1, hτ2⟩
    · left; rw [abs_of_neg h0] at hre1; exact ⟨by linarith [hle.1], by linarith, hτ1, hτ2⟩
  have hbd := hK τ (imPt t ht) (by linarith) (by simp only [imPt_im]; linarith) hre2
    (hD_out τ hmem (imPt t ht) (by simp) (by simp) (by simp only [imPt_im]; exact ht23))
  simp only [imPt_im] at hbd
  cases s <;> cases p
  · exact hbd.1
  · exact hbd.2.1
  · exact hbd.2.2.1
  · exact hbd.2.2.2.1
  · exact hbd.2.2.2.2.1
  · exact hbd.2.2.2.2.2

/-- Measurability of the part kernel along the vertical ray `i u`, `u > a > 0`, off the axis. -/
private lemma Sector.aestronglyMeasurable_kerP_ray_off (s : Sector) (p : Part) {τ : ℍ}
    (hre1 : 1 / 25 ≤ |τ.re|) (hre2 : |τ.re| ≤ 7 / 8) (him : 7 / 10 ≤ τ.im) {a : ℝ}
    (ha : 0 < a) :
    AEStronglyMeasurable (fun u : ℝ => s.kerP p τ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi a)) := by
  refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
  have hu0 : (0 : ℝ) < u := lt_trans ha hu
  exact (s.continuousAt_kerP_comp p (f := fun u : ℝ => I * (u : ℂ))
    (by fun_prop : Continuous fun u : ℝ => I * (u : ℂ)).continuousAt (by simpa using hu0)
    (lo_ray_orbit_disjoint hre1 hre2 him hu0)).continuousWithinAt

/-- Measurability of `g3P` along the line `Im w = 3/2`, for `7/10 ≤ Im τ ≤ 7/5`. -/
private lemma Sector.aestronglyMeasurable_g3P_line_three_halves (s : Sector) (p : Part)
    {τ : ℍ} (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) :
    AEStronglyMeasurable
      (fun x : ℝ => s.g3P p τ (ofComplex ((x : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)) := by
  refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun x => ?_)
  let z : ℍ := ⟨(x : ℂ) + ((3 / 2 : ℝ) : ℂ) * I, by simp⟩
  have hd := s.differentiableAt_g3P_z p (τ := τ) (z := z)
    (S_line_three_halves_orbit_disjoint him1 him2 (by simp [z]))
  exact hd.continuousAt.comp_of_eq
    ((Complex.continuous_ofReal.add continuous_const).continuousAt) rfl

/-- `g3P` bound on `Im w = 3/2`, `Re w ∈ [-1, 1]`, for `|Re τ| ≤ 1, 7/10 ≤ Im τ ≤ 7/5`. -/
private lemma Sector.exists_bound_lo_line (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 1 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖s.g3P p τ (ofComplex ((x : ℂ) + ((3 / 2 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := s.exists_bound_on_line_three_halves
  refine ⟨C + 3 * π * C, by positivity, fun τ hre h1 h2 x hx1 hx2 => ?_⟩
  rw [ofComplex_line (by norm_num)]
  obtain ⟨hg, hgB⟩ := h τ hre h1 h2 x hx1 hx2
  have hpC : 0 ≤ 3 * π * C := by positivity
  cases p
  · -- `g3A = g3 - πiτ g3B`, with `‖τ‖ ≤ |Re τ| + Im τ ≤ 3`
    have hτ : ‖(τ : ℂ)‖ ≤ 3 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos τ.im_pos]; linarith
    set w : ℍ := ⟨(x : ℂ) + (3 / 2 : ℝ) * I, by simp⟩
    have heq : s.g3P .A τ w = s.g3 τ w - π * I * (τ : ℂ) * s.g3B τ w := by
      rw [s.g3_eq]; simp only [Sector.g3P]; ring
    change ‖s.g3P .A τ w‖ ≤ _
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have : π * ‖(τ : ℂ)‖ * ‖s.g3B τ w‖ ≤ π * 3 * C := by
      have := Real.pi_pos
      gcongr
    linarith
  · exact hgB.trans (by linarith)
  · exact hg.trans (by linarith)

/-- `Φ_s` bounds on the `lo` left detour and on the ray `t ≥ 3/2`, near the axis. -/
private lemma Sector.exists_bound_lo_detour (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      (∀ z : ℍ,
        z ∈ boxSet (-1 / 3) 0 (2 / 3) (2 / 3) ∪ boxSet (-1 / 3) (-1 / 3) (2 / 3) (3 / 2) ∪
            boxSet (-1 / 3) 0 (3 / 2) (3 / 2) →
          ‖s.kerP p τ z‖ ≤ C) ∧
      (∀ (t : ℝ) (ht : 0 < t), 3 / 2 ≤ t →
        ‖s.kerP p τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)) := by
  obtain ⟨C, hC, h⟩ := exists_bound_on_detour_and_ray
  refine ⟨C, hC, fun τ hre h1 h2 => ?_⟩
  obtain ⟨hz, ht⟩ := h τ hre h1 h2
  cases s <;> cases p
  · exact ⟨fun z hz' => (hz z hz').1, fun t ht' h => (ht t ht' h).1⟩
  · exact ⟨fun z hz' => (hz z hz').2.1, fun t ht' h => (ht t ht' h).2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.1, fun t ht' h => (ht t ht' h).2.2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.2.1, fun t ht' h => (ht t ht' h).2.2.2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.2.2.1, fun t ht' h => (ht t ht' h).2.2.2.2.1⟩
  · exact ⟨fun z hz' => (hz z hz').2.2.2.2.2, fun t ht' h => (ht t ht' h).2.2.2.2.2⟩

/-- Integrability of the vertical-ray integrand on `(a, ∞)`, `a > 0`, from exponential decay. -/
private lemma integrableOn_vert_integrand {φ : ℍ → ℂ} {a C r2 : ℝ} (ha : 0 < a)
    (hr2 : 0 ≤ r2)
    (hmeas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi a)))
    (hbd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi a)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) :
    IntegrableOn (fun u : ℝ =>
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi a) volume := by
  have hexp : IntegrableOn (fun u : ℝ => (a ^ 4)⁻¹ * (C * Real.exp (-π * u))) (Set.Ioi a)
      volume := ((exp_neg_integrableOn_Ioi a Real.pi_pos).const_mul C).const_mul _
  have hm1 : Measurable fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ := by fun_prop
  have hm2 : Measurable fun u : ℝ => cexp (-π * (r2 : ℂ) / (u : ℂ)) := by fun_prop
  refine hexp.mono' ((hm1.aestronglyMeasurable.mul hmeas).mul hm2.aestronglyMeasurable) ?_
  filter_upwards [hbd, ae_restrict_mem measurableSet_Ioi] with u hu hu1
  have hua : a < u := hu1
  have hu0 : (0 : ℝ) < u := by linarith
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu0, Complex.norm_exp]
  have h1 : (u ^ 4)⁻¹ ≤ (a ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hua.le 4)
  have h2 : Real.exp (-π * (r2 : ℂ) / (u : ℂ)).re ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (-π * (r2 : ℂ) / (u : ℂ)).re = -π * r2 / u := by
      rw [show (-π * (r2 : ℂ) / (u : ℂ)) = ((-π * r2 / u : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hu0.le
  calc (u ^ 4)⁻¹ * ‖φ (ofComplex (I * (u : ℂ)))‖ * Real.exp (-π * (r2 : ℂ) / (u : ℂ)).re
      ≤ (a ^ 4)⁻¹ * ‖φ (ofComplex (I * (u : ℂ)))‖ * 1 := by gcongr
    _ ≤ (a ^ 4)⁻¹ * (C * Real.exp (-π * u)) := by rw [mul_one]; gcongr

private lemma mk_im' {w : ℂ} (h : 0 < w.im) : (⟨w, h⟩ : ℍ).im = w.im := rfl

/-- The seminorm constant of `exists_schwartzMap_Trect` (kernel-independent). -/
private def trectK (Y : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  2 * schwartzGaussianConst 8 p q π *
      (∫ u in Set.Ioi Y⁻¹, (Y⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + (Y⁻¹)⁻¹)) ^ q) +
    schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
    schwartzGaussianConst 8 p q (π * Y) *
      (∫ t in Set.Ioi Y, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q)

/-- The off-axis `lo` Schwartz functions, with seminorm bounds uniform on the box. -/
private lemma Sector.lo_off_data (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℂ}, 1 / 25 ≤ |τ.re| → |τ.re| ≤ 7 / 8 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectVal s (3 / 2) (s.kerP p (ofComplex τ))
        (s.g3P p (ofComplex τ)) (‖x‖ ^ 2)) ∧ Radial f ∧
        ∀ k q, SchwartzMap.seminorm ℝ k q f ≤ trectK (3 / 2) k q * C := by
  obtain ⟨C₁, hC₁, hb₁⟩ := s.exists_bound_lo_kerP_on_ray p
  obtain ⟨C₂, hC₂, hb₂⟩ := s.exists_bound_lo_line p
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁.le, fun {τ} hre1 hre2 him1 him2 => ?_⟩
  obtain ⟨hr, hi⟩ := ofComplex_re_im (τ := τ) (by linarith)
  set τ' : ℍ := ofComplex τ
  have hr1 : 1 / 25 ≤ |τ'.re| := by rw [hr]; exact hre1
  have hr2 : |τ'.re| ≤ 7 / 8 := by rw [hr]; exact hre2
  have h1 : 7 / 10 ≤ τ'.im := by rw [hi]; exact him1
  have h2 : τ'.im ≤ 7 / 5 := by rw [hi]; exact him2
  have hmin : min (3 / 2 : ℝ)⁻¹ (3 / 2) = 2 / 3 := by norm_num
  obtain ⟨f, hf, hrad, hsem⟩ := exists_schwartzMap_Trect s (Y := 3 / 2) (C := max C₁ C₂)
    (by norm_num) (le_max_of_le_left hC₁.le) (φ := s.kerP p τ') (g3 := s.g3P p τ')
    (by rw [hmin]; exact s.aestronglyMeasurable_kerP_ray_off p hr1 hr2 h1 (by norm_num))
    (by
      rw [hmin]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (2 / 3 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      rw [ofComplex_I_mul hu0]
      refine (hb₁ τ' hr1 hr2 h1 h2 u hu0 hu'.le).trans ?_
      gcongr; exact le_max_left _ _)
    (s.aestronglyMeasurable_g3P_line_three_halves p h1 h2)
    (fun x hx => (hb₂ τ' (by linarith) h1 h2 x hx.1 hx.2).trans (le_max_right _ _))
  exact ⟨f, hf, hrad, hsem⟩

/-- The off-axis `lo` Schwartz function: the plain height-`3/2` operator of `Φ_s`. -/
private lemma Sector.exists_schwartz_lo_off (s : Sector) (p : Part) {τ : ℂ} (hre1 : 1 / 25 ≤ |τ.re|)
    (hre2 : |τ.re| ≤ 7 / 8) (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) :
    ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectVal s (3 / 2) (s.kerP p (ofComplex τ))
      (s.g3P p (ofComplex τ)) (‖x‖ ^ 2)) ∧ Radial f := by
  obtain ⟨C, -, h⟩ := s.lo_off_data p
  obtain ⟨f, hf, hrad, -⟩ := h hre1 hre2 him1 him2
  exact ⟨f, hf, hrad⟩

/-- The near-axis `lo` Schwartz function: the height-`3/2` operator of `Φ_s` with the vertical
ray detoured to `Re w = -1/3` between heights `2/3` and `3/2`. -/
private lemma Sector.lo_near_data (s : Sector) (p : Part) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℂ}, |τ.re| ≤ 2 / 25 → 7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 →
      ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectDetourVertVal s (3 / 2) (3 / 2)
        (s.kerP p (ofComplex τ)) (s.g3P p (ofComplex τ)) (‖x‖ ^ 2)) ∧ Radial f ∧
        ∀ k q, SchwartzMap.seminorm ℝ k q f ≤ trectDetourVertK (3 / 2) (3 / 2) k q * C := by
  obtain ⟨C₁, hC₁, hb₁⟩ := s.exists_bound_lo_detour p
  obtain ⟨C₂, hC₂, hb₂⟩ := s.exists_bound_lo_line p
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁.le, fun {τ} hre him1 him2 => ?_⟩
  obtain ⟨hr, hi⟩ := ofComplex_re_im (τ := τ) (by linarith)
  set τ' : ℍ := ofComplex τ
  have hre' : |τ'.re| ≤ 2 / 25 := by rw [hr]; exact hre
  have h1 : 7 / 10 ≤ τ'.im := by rw [hi]; exact him1
  have h2 : τ'.im ≤ 7 / 5 := by rw [hi]; exact him2
  obtain ⟨hdet, hray⟩ := hb₁ τ' hre' h1 h2
  have hdisj := lo_detour_orbit_disjoint hre' h1 h2
  have hC : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁.le
  obtain ⟨K, hK, -, f, hf, hrad, hsem⟩ := exists_schwartzMap_TrectDetourVert s (Y := 3 / 2)
    (Ytop := 3 / 2) (C := max C₁ C₂) (by norm_num) (by norm_num) hC
    (φ := s.kerP p τ') (g3 := s.g3P p τ')
    (by
      refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun x => ?_)
      refine s.continuousAt_kerP_comp p (by fun_prop) (by simp) (hdisj _ (Or.inl ?_))
      rw [mk_im']; simp)
    (by
      intro x hx
      refine (hdet _ ?_).trans (le_max_left _ _)
      left; left
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2])
    (by
      refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioc
      have hy1 : 2 / 3 < y := by have := hy.1; norm_num at this; exact this
      refine (s.continuousAt_kerP_comp p (by fun_prop) (by simp; linarith)
        (hdisj _ (Or.inr (Or.inl ⟨?_, ?_⟩)))).continuousWithinAt
      · simp
      · simp; linarith)
    (by
      intro y hy
      have hy1 : 2 / 3 < y := by have := hy.1; norm_num at this; exact this
      have hy2 : y ≤ 3 / 2 := hy.2
      refine (hdet _ ?_).trans (le_max_left _ _)
      left; right
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num <;> linarith)
    (by
      refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun x => ?_)
      refine s.continuousAt_kerP_comp p (by fun_prop) (by simp) (hdisj _ (Or.inr (Or.inr ?_)))
      rw [mk_im']; simp)
    (by
      intro x hx
      refine (hdet _ ?_).trans (le_max_left _ _)
      right
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [hx.1, hx.2])
    (by
      rw [min_self]
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
      have hu1 : (3 / 2 : ℝ) < u := hu
      refine (s.continuousAt_kerP_comp p (f := fun u : ℝ => I * (u : ℂ)) (by fun_prop)
        (by simp; linarith) (hdisj _ (Or.inr (Or.inr ?_)))).continuousWithinAt
      rw [mk_im']; simp; linarith)
    (by
      rw [min_self]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : (3 / 2 : ℝ) < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      rw [ofComplex_I_mul hu0]
      refine (hray u hu0 hu1.le).trans ?_
      gcongr; exact le_max_left _ _)
    (s.aestronglyMeasurable_g3P_line_three_halves p h1 h2)
    (fun x hx => (hb₂ τ' (by linarith) h1 h2 x hx.1 hx.2).trans (le_max_right _ _))
  subst hK
  exact ⟨f, hf, hrad, hsem⟩

private lemma Sector.exists_schwartz_lo_near (s : Sector) (p : Part) {τ : ℂ} (hre : |τ.re| ≤ 2 / 25)
    (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) :
    ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectDetourVertVal s (3 / 2) (3 / 2)
      (s.kerP p (ofComplex τ)) (s.g3P p (ofComplex τ)) (‖x‖ ^ 2)) ∧ Radial f := by
  obtain ⟨C, -, h⟩ := s.lo_near_data p
  obtain ⟨f, hf, hrad, -⟩ := h hre him1 him2
  exact ⟨f, hf, hrad⟩

/-- The open centre rectangle `|Re w| < 2/5, Im w > 25/46` of the `lo` family. -/
private def centerLo : Set ℂ := {w | |w.re| < 2 / 5 ∧ 25 / 46 < w.im}

private lemma isOpen_centerLo : IsOpen centerLo :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

private lemma box_sub_centerLo :
    Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc (3 / 2 : ℝ)⁻¹ (3 / 2) ⊆ centerLo := by
  rintro w ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
  refine ⟨?_, by norm_num at h3; linarith⟩
  rw [abs_lt]; constructor <;> linarith

/-- Off `τ` and `S • τ`, the kernel `Φ_s(τ, ·)` is holomorphic on the centre rectangle. -/
private lemma Sector.differentiableAt_phi_centerLo (s : Sector) (p : Part) {τ : ℍ}
    (hre : |τ.re| ≤ 2 / 25) (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) {z : ℂ}
    (hz : z ∈ centerLo) (hne1 : z ≠ (τ : ℂ)) (hne2 : z ≠ ((ModularGroup.S • τ : ℍ) : ℂ)) :
    DifferentiableAt ℂ (fun w => s.kerP p τ (ofComplex w)) z := by
  have hz0 : 0 < z.im := by linarith [hz.2]
  let zz : ℍ := ⟨z, hz0⟩
  refine s.differentiableAt_kerP_z p (τ := τ) (z := zz) fun γ heq => ?_
  rcases orbit_in_center_rect_lo hre him1 him2 (w := zz) hz.1 hz.2 heq with h | h
  · exact hne1 (congrArg UpperHalfPlane.coe h)
  · exact hne2 (congrArg UpperHalfPlane.coe h)

/-- On the overlap `1/25 ≤ |Re τ| ≤ 2/25` the detoured and plain `lo` operators agree. -/
private lemma Sector.lo_detour_eq (s : Sector) (p : Part) {τ : ℍ} (hre1 : 1 / 25 ≤ |τ.re|)
    (hre : |τ.re| ≤ 2 / 25) (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) {r2 : ℝ}
    (hr2 : 0 ≤ r2) (hp : p = .F ∨ τ.re < 0) :
    TrectDetourVertVal s (3 / 2) (3 / 2) (s.kerP p τ) (s.g3P p τ) r2 =
      TrectVal s (3 / 2) (s.kerP p τ) (s.g3P p τ) r2 := by
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_lo_kerP_on_ray p
  have hint : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi (3 / 2 : ℝ)⁻¹) volume := by
    refine integrableOn_vert_integrand (C := C) (by norm_num) hr2
      (s.aestronglyMeasurable_kerP_ray_off p hre1 (by linarith) him1 (by norm_num)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (2 / 3 : ℝ) < u := by norm_num at hu; exact hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    exact hbd τ hre1 (by linarith) him1 him2 u hu0 hu'.le
  obtain ⟨hSre, hSim1, hSim2⟩ := S_smul_lo_bounds hre him1 him2
  have hτre : τ.re ≠ 0 := fun h => by rw [h, abs_zero] at hre1; norm_num at hre1
  have hE4 := E₄_ne_zero_of_strip hre him1
  have hE6 := E₆_ne_zero_of_strip_ne_I hre him1 (fun h => hτre (by rw [h]; simp))
  have hre' := abs_le.mp hre
  have hSre' := abs_le.mp hSre
  have hYtop : (3 / 2 : ℝ)⁻¹ < 3 / 2 := by norm_num
  have hV : TvertDetourVal s (3 / 2) (3 / 2) (s.kerP p τ) r2 =
      TvertVal s (3 / 2) (s.kerP p τ) r2 := by
    rcases lt_or_gt_of_ne hτre with h0 | h0
    · -- `Re τ < 0`: `τ` is inside the detour rectangle, `S • τ` (with `Re > 0`) is not
      have hSpos : 0 < (ModularGroup.S • τ).re := by
        rw [(S_smul_re_im τ).1]
        exact div_pos (by linarith) (by have := τ.im_pos; positivity)
      let V : Set ℂ := centerLo \ {((ModularGroup.S • τ : ℍ) : ℂ)}
      have hVo : IsOpen V := isOpen_centerLo.sdiff isClosed_singleton
      have hsub : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc (3 / 2 : ℝ)⁻¹ (3 / 2) ⊆ V := by
        intro w hw
        refine ⟨box_sub_centerLo hw, fun h => ?_⟩
        have : w.re = (ModularGroup.S • τ).re := by rw [Set.mem_singleton_iff.mp h]; rfl
        linarith [hw.1.2]
      refine TvertDetourVal_eq_TvertVal s (by norm_num) hYtop (s_fin := {(τ : ℂ)}) r2 hVo hsub
        ?_ ?_ ?_ hint
      · intro c hc
        rw [Finset.mem_singleton] at hc
        subst hc
        refine ⟨⟨by simp; linarith, by simpa using h0.le⟩, ⟨?_, ?_⟩⟩
        · simp; norm_num; linarith
        · simp; linarith
      · intro z hz
        refine (s.differentiableAt_phi_centerLo p hre him1 him2 hz.1.1 (by simpa using hz.2)
          (by simpa using hz.1.2)).differentiableWithinAt
      · intro c hc
        rw [Finset.mem_singleton] at hc
        subst hc
        exact s.exists_tendsto_kerP_at_self p hE4 hE6
    · -- `Re τ > 0`: `S • τ` is inside the detour rectangle, `τ` is not; only `Φ_s` is regular
      obtain rfl : p = .F := hp.resolve_right (not_lt.mpr h0.le)
      have hSneg : (ModularGroup.S • τ).re < 0 := by
        rw [(S_smul_re_im τ).1]
        exact div_neg_of_neg_of_pos (by linarith) (by have := τ.im_pos; positivity)
      let V : Set ℂ := centerLo \ {(τ : ℂ)}
      have hVo : IsOpen V := isOpen_centerLo.sdiff isClosed_singleton
      have hsub : Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc (3 / 2 : ℝ)⁻¹ (3 / 2) ⊆ V := by
        intro w hw
        refine ⟨box_sub_centerLo hw, fun h => ?_⟩
        have : w.re = τ.re := by rw [Set.mem_singleton_iff.mp h]; rfl
        linarith [hw.1.2]
      refine TvertDetourVal_eq_TvertVal s (by norm_num) hYtop
        (s_fin := {((ModularGroup.S • τ : ℍ) : ℂ)}) r2 hVo hsub ?_ ?_ ?_ hint
      · intro c hc
        rw [Finset.mem_singleton] at hc
        subst hc
        have h23 : (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, h23] <;> linarith
      · intro z hz
        refine (s.differentiableAt_phi_centerLo .F hre him1 him2 hz.1.1 (by simpa using hz.1.2)
          (by simpa using hz.2)).differentiableWithinAt
      · intro c hc
        rw [Finset.mem_singleton] at hc
        subst hc
        exact s.exists_tendsto_phi_at_S hE4 hE6
  unfold TrectDetourVertVal TrectVal TraysVal
  rw [hV]

/-- The near-axis `lo` Schwartz family of part `p`: the detoured height-`3/2` operator for
`|Re τ| ≤ 2/25, 7/10 ≤ Im τ ≤ 7/5`, and `0` elsewhere. -/
private def Sector.loNearP (s : Sector) (p : Part) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if h : |τ.re| ≤ 2 / 25 ∧ 7 / 10 ≤ τ.im ∧ τ.im ≤ 7 / 5 then
    (s.exists_schwartz_lo_near p h.1 h.2.1 h.2.2).choose
  else 0

/-- The off-axis `lo` Schwartz family of part `p`: the plain height-`3/2` operator for
`1/25 ≤ |Re τ| ≤ 7/8, 7/10 ≤ Im τ ≤ 7/5`, and `0` elsewhere. -/
private def Sector.loOffP (s : Sector) (p : Part) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if h : 1 / 25 ≤ |τ.re| ∧ |τ.re| ≤ 7 / 8 ∧ 7 / 10 ≤ τ.im ∧ τ.im ≤ 7 / 5 then
    (s.exists_schwartz_lo_off p h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

/-- The `lo` Schwartz family of `Φ_s`: the detoured height-`3/2` operator for `|Re τ| ≤ 2/25`,
the plain one for `2/25 < |Re τ| ≤ 7/8` (both for `7/10 ≤ Im τ ≤ 7/5`), and `0` elsewhere. -/
private def Sector.loF (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if |τ.re| ≤ 2 / 25 ∧ 7 / 10 ≤ τ.im ∧ τ.im ≤ 7 / 5 then s.loNearP .F τ else s.loOffP .F τ

private lemma Sector.loNearP_apply (s : Sector) (p : Part) {τ : ℂ} (hre : |τ.re| ≤ 2 / 25)
    (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) (x : E8) :
    s.loNearP p τ x = TrectDetourVertVal s (3 / 2) (3 / 2) (s.kerP p (ofComplex τ))
      (s.g3P p (ofComplex τ)) (‖x‖ ^ 2) := by
  unfold Sector.loNearP
  rw [dite_eq_left ⟨hre, him1, him2⟩]
  generalize_proofs hh
  exact hh.choose_spec.1 x

private lemma Sector.loOffP_apply (s : Sector) (p : Part) {τ : ℂ} (hre1 : 1 / 25 ≤ |τ.re|)
    (hre2 : |τ.re| ≤ 7 / 8) (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) (x : E8) :
    s.loOffP p τ x = TrectVal s (3 / 2) (s.kerP p (ofComplex τ)) (s.g3P p (ofComplex τ))
      (‖x‖ ^ 2) := by
  unfold Sector.loOffP
  rw [dite_eq_left ⟨hre1, hre2, him1, him2⟩]
  generalize_proofs hh
  exact hh.choose_spec.1 x

private lemma Sector.loNearP_radial (s : Sector) (p : Part) (τ : ℂ) : Radial (s.loNearP p τ) := by
  unfold Sector.loNearP
  split_ifs with h
  · generalize_proofs hh
    exact hh.choose_spec.2
  · intro x y _; simp

private lemma Sector.loOffP_radial (s : Sector) (p : Part) (τ : ℂ) : Radial (s.loOffP p τ) := by
  unfold Sector.loOffP
  split_ifs with h
  · generalize_proofs hh
    exact hh.choose_spec.2
  · intro x y _; simp

/-- On the overlap `1/25 ≤ |Re τ| ≤ 2/25` the near and off families agree, for `Φ_s` on both
sides and for every part on the left side `Re τ < 0`. -/
private lemma Sector.loNearP_eq_loOffP (s : Sector) (p : Part) {τ : ℂ} (hre1 : 1 / 25 ≤ |τ.re|)
    (hre : |τ.re| ≤ 2 / 25) (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5)
    (hp : p = .F ∨ τ.re < 0) : s.loNearP p τ = s.loOffP p τ := by
  ext x
  obtain ⟨hr, hi⟩ := ofComplex_re_im (τ := τ) (by linarith)
  rw [s.loNearP_apply p hre him1 him2, s.loOffP_apply p hre1 (by linarith) him1 him2]
  exact s.lo_detour_eq p (by rwa [hr]) (by rwa [hr]) (by rwa [hi]) (by rwa [hi])
    (by positivity) (by rwa [hr])

private lemma Sector.loF_apply_near (s : Sector) {τ : ℂ} (hre : |τ.re| ≤ 2 / 25)
    (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) (x : E8) :
    s.loF τ x = TrectDetourVertVal s (3 / 2) (3 / 2) (s.kerP .F (ofComplex τ))
      (s.g3P .F (ofComplex τ)) (‖x‖ ^ 2) := by
  unfold Sector.loF
  rw [ite_eq_left ⟨hre, him1, him2⟩]
  exact s.loNearP_apply .F hre him1 him2 x

private lemma Sector.loF_eq_loOffP (s : Sector) {τ : ℂ} (hre1 : 1 / 25 ≤ |τ.re|)
    (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) : s.loF τ = s.loOffP .F τ := by
  unfold Sector.loF
  split_ifs with h
  · exact s.loNearP_eq_loOffP .F hre1 h.1 him1 him2 (Or.inl rfl)
  · rfl

private lemma Sector.loF_apply_off (s : Sector) {τ : ℂ} (hre1 : 1 / 25 ≤ |τ.re|)
    (hre2 : |τ.re| ≤ 7 / 8) (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) (x : E8) :
    s.loF τ x = TrectVal s (3 / 2) (s.kerP .F (ofComplex τ)) (s.g3P .F (ofComplex τ))
      (‖x‖ ^ 2) := by
  rw [s.loF_eq_loOffP hre1 him1 him2]
  exact s.loOffP_apply .F hre1 hre2 him1 him2 x

private lemma Sector.loF_radial (s : Sector) (τ : ℂ) : Radial (s.loF τ) := by
  unfold Sector.loF
  split_ifs
  · exact s.loNearP_radial .F τ
  · exact s.loOffP_radial .F τ

/-- The open off-axis part `1/25 < |Re w| < 7/8, 7/10 < Im w < 7/5` of the `lo` box. -/
private def loOff : Set ℂ :=
  {w | 1 / 25 < |w.re| ∧ |w.re| < 7 / 8 ∧ 7 / 10 < w.im ∧ w.im < 7 / 5}

private lemma isOpen_loOff : IsOpen loOff :=
  (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re)).inter
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)))

/-- Holomorphy of the `lo` family off the axis, at the level of every `iteratedFDeriv`
evaluation. -/
private lemma Sector.differentiableAt_loOffP (s : Sector) (p : Part) {w₀ : ℂ} (hw₀ : w₀ ∈ loOff)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.loOffP p w) x v) w₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_loOff w₀ hw₀
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_lo_kerP_on_ray p
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_lo_line p
  have hmin : min (3 / 2 : ℝ)⁻¹ (3 / 2) = 2 / 3 := by norm_num
  have hreg : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), w ∈ loOff := fun w hw =>
    hball (by rwa [show 2 * (ε / 2) = ε by ring] at hw)
  have hof_coe : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ((ofComplex w : ℍ) : ℂ) = w := by
    intro w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [(hreg w hw).2.2.1])]
  have hτ : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)),
      1 / 25 ≤ |(ofComplex w).re| ∧ |(ofComplex w).re| ≤ 7 / 8 ∧ 7 / 10 ≤ (ofComplex w).im ∧
        (ofComplex w).im ≤ 7 / 5 := by
    intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hreg w hw
    obtain ⟨hr, hi⟩ := ofComplex_re_im (τ := w) (by linarith)
    rw [hr, hi]; exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine differentiableAt_Trect_deriv s (Y := 3 / 2) (C := max C₁ C₂) (r := ε / 2)
    (by norm_num) (le_max_of_le_left hC₁.le) (half_pos hε) (w₀ := w₀)
    (φ := fun w => s.kerP p (ofComplex w)) (g3 := fun w => s.g3P p (ofComplex w))
    (F := s.loOffP p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ q x v
  · intro w hw y
    obtain ⟨h1, h2, h3, h4⟩ := hreg w hw
    exact s.loOffP_apply p h1.le h2.le h3.le h4.le y
  · intro w hw
    obtain ⟨h1, h2, h3, -⟩ := hτ w hw
    rw [hmin]; exact s.aestronglyMeasurable_kerP_ray_off p h1 h2 h3 (by norm_num)
  · intro u hu
    rw [hmin] at hu
    have hu0 : (0 : ℝ) < u := lt_trans (by norm_num) hu
    refine s.differentiableOn_kerP_tau p fun w hw => ⟨by linarith [(hreg w hw).2.2.1], ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := hτ w hw
    rw [ofComplex_I_mul hu0]
    exact lo_ray_orbit_disjoint h1 h2 h3 hu0
  · intro w hw u hu
    rw [hmin] at hu
    have hu' : (2 / 3 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    obtain ⟨h1, h2, h3, h4⟩ := hτ w hw
    rw [ofComplex_I_mul hu0]
    refine (h₁ _ h1 h2 h3 h4 u hu0 hu'.le).trans ?_
    gcongr; exact le_max_left _ _
  · intro w hw
    obtain ⟨-, -, h3, h4⟩ := hτ w hw
    exact s.aestronglyMeasurable_g3P_line_three_halves p h3 h4
  · intro y _
    refine fun w hw => ?_
    obtain ⟨-, -, h3, h4⟩ := hτ w hw
    let z : ℍ := ⟨(y : ℂ) + ((3 / 2 : ℝ) : ℂ) * I, by simp⟩
    have hd := s.differentiableAt_g3P_tau p (τ := ofComplex w) (z := z)
      (S_line_three_halves_orbit_disjoint h3 h4 (by simp [z]))
    rw [hof_coe w hw] at hd
    rw [ofComplex_line (by norm_num)]
    exact hd.differentiableWithinAt
  · intro w hw y hy
    obtain ⟨-, h2, h3, h4⟩ := hτ w hw
    exact (h₂ _ (by linarith) h3 h4 y hy.1 hy.2).trans (le_max_right _ _)

/-- Holomorphy of the `lo` family near the imaginary axis (`|Re τ| < 2/25`), via the left
detour of the vertical ray. -/
private lemma Sector.differentiableAt_loNearP (s : Sector) (p : Part) {w₀ : ℂ}
    (hre₀ : |w₀.re| < 2 / 25) (him₁ : 7 / 10 < w₀.im) (him₂ : w₀.im < 7 / 5) (q : ℕ) (x : E8)
    (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.loNearP p w) x v) w₀ := by
  let N : Set ℂ := {w | |w.re| < 2 / 25 ∧ 7 / 10 < w.im ∧ w.im < 7 / 5}
  have hN : IsOpen N :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hN w₀ ⟨hre₀, him₁, him₂⟩
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_lo_detour p
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_lo_line p
  have hreg : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), w ∈ N := fun w hw =>
    hball (by rwa [show 2 * (ε / 2) = ε by ring] at hw)
  have hof_coe : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ((ofComplex w : ℍ) : ℂ) = w := by
    intro w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [(hreg w hw).2.1])]
  have hτ : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)),
      0 < w.im ∧ |(ofComplex w).re| ≤ 2 / 25 ∧ 7 / 10 ≤ (ofComplex w).im ∧
        (ofComplex w).im ≤ 7 / 5 := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    obtain ⟨hr, hi⟩ := ofComplex_re_im (τ := w) (by linarith)
    rw [hr, hi]; exact ⟨by linarith, h1.le, h2.le, h3.le⟩
  have hdisj : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ∀ z : ℍ,
      (z.im = 2 / 3 ∨ (z.re = -1 / 3 ∧ 2 / 3 ≤ z.im) ∨ 3 / 2 ≤ z.im) →
        ∀ γ : SL(2, ℤ), z ≠ γ • ofComplex w := by
    intro w hw z hz γ
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    exact lo_detour_orbit_disjoint h1 h2 h3 z hz γ
  have hC : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁.le
  refine differentiableAt_TrectDetourVert_deriv s (Y := 3 / 2) (Ytop := 3 / 2) (C := max C₁ C₂)
    (r := ε / 2) (by norm_num) (by norm_num) hC (half_pos hε) (w₀ := w₀)
    (φ := fun w => s.kerP p (ofComplex w)) (g3 := fun w => s.g3P p (ofComplex w))
    (F := s.loNearP p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q x v
  · intro w hw y
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    exact s.loNearP_apply p h1.le h2.le h3.le y
  -- bottom piece `Im = 2/3`
  · intro w hw
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    refine s.continuousAt_kerP_comp p (by fun_prop) (by simp) (hdisj w hw _ (Or.inl ?_))
    rw [mk_im']; simp
  · intro y _
    refine s.differentiableOn_kerP_tau p fun w hw => ⟨(hτ w hw).1, hdisj w hw _ (Or.inl ?_)⟩
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp), mk_im']; simp
  · intro w hw y hy
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    refine ((h₁ _ h1 h2 h3).1 _ ?_).trans (le_max_left _ _)
    left; left
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [hy.1, hy.2]
  -- left piece `Re = -1/3`
  · intro w hw
    refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioc
    have hy1 : 2 / 3 < y := by have := hy.1; norm_num at this; exact this
    refine (s.continuousAt_kerP_comp p (by fun_prop) (by simp; linarith)
      (hdisj w hw _ (Or.inr (Or.inl ⟨?_, ?_⟩)))).continuousWithinAt
    · simp
    · simp; linarith
  · intro y hy
    have hy1 : 2 / 3 < y := by have := hy.1; norm_num at this; exact this
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inl ?_))⟩
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith)]
    exact ⟨by simp, by simp; linarith⟩
  · intro w hw y hy
    have hy1 : 2 / 3 < y := by have := hy.1; norm_num at this; exact this
    have hy2 : y ≤ 3 / 2 := hy.2
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    refine ((h₁ _ h1 h2 h3).1 _ ?_).trans (le_max_left _ _)
    left; right
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num <;> linarith
  -- top piece `Im = 3/2`
  · intro w hw
    refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    refine s.continuousAt_kerP_comp p (by fun_prop) (by simp)
      (hdisj w hw _ (Or.inr (Or.inr ?_)))
    rw [mk_im']; simp
  · intro y _
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inr ?_))⟩
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp), mk_im']; simp
  · intro w hw y hy
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    refine ((h₁ _ h1 h2 h3).1 _ ?_).trans (le_max_left _ _)
    right
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [hy.1, hy.2]
  -- the ray above `3/2`
  · intro w hw
    rw [min_self]
    refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu1 : (3 / 2 : ℝ) < u := hu
    refine (s.continuousAt_kerP_comp p (f := fun u : ℝ => I * (u : ℂ)) (by fun_prop)
      (by simp; linarith) (hdisj w hw _ (Or.inr (Or.inr ?_)))).continuousWithinAt
    rw [mk_im']; simp; linarith
  · intro u hu
    rw [min_self] at hu
    have hu1 : (3 / 2 : ℝ) < u := hu
    refine s.differentiableOn_kerP_tau p fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inr ?_))⟩
    rw [ofComplex_I_mul (by linarith)]
    simp only [imPt_im]; linarith
  · intro w hw u hu
    rw [min_self] at hu
    have hu1 : (3 / 2 : ℝ) < u := hu
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    rw [ofComplex_I_mul (by linarith)]
    refine ((h₁ _ h1 h2 h3).2 u _ hu1.le).trans ?_
    gcongr; exact le_max_left _ _
  -- the horizontal line `Im = 3/2`
  · intro w hw
    obtain ⟨-, -, h3, h4⟩ := hτ w hw
    exact s.aestronglyMeasurable_g3P_line_three_halves p h3 h4
  · intro y _
    refine fun w hw => ?_
    obtain ⟨-, -, h3, h4⟩ := hτ w hw
    let z : ℍ := ⟨(y : ℂ) + ((3 / 2 : ℝ) : ℂ) * I, by simp⟩
    have hd := s.differentiableAt_g3P_tau p (τ := ofComplex w) (z := z)
      (S_line_three_halves_orbit_disjoint h3 h4 (by simp [z]))
    rw [hof_coe w hw] at hd
    rw [ofComplex_line (by norm_num)]
    exact hd.differentiableWithinAt
  · intro w hw y hy
    obtain ⟨-, h2, h3, h4⟩ := hτ w hw
    have h2' : |(ofComplex w).re| ≤ 1 := by linarith
    exact (h₂ _ h2' h3 h4 y hy.1 hy.2).trans (le_max_right _ _)

/-- The `lo` family of `Φ_s` is holomorphic on the open box `|Re τ| < 7/8, 7/10 < Im τ < 7/5`,
at the level of every `iteratedFDeriv` evaluation. -/
private lemma Sector.differentiableAt_loF (s : Sector) {w₀ : ℂ} (hre : |w₀.re| < 7 / 8)
    (him₁ : 7 / 10 < w₀.im) (him₂ : w₀.im < 7 / 5) (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.loF w) x v) w₀ := by
  rcases lt_or_ge |w₀.re| (2 / 25) with h | h
  · let N : Set ℂ := {w | |w.re| < 2 / 25 ∧ 7 / 10 < w.im ∧ w.im < 7 / 5}
    have hN : IsOpen N :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    refine (s.differentiableAt_loNearP .F h him₁ him₂ q x v).congr_of_eventuallyEq ?_
    filter_upwards [hN.mem_nhds ⟨h, him₁, him₂⟩] with w hw
    unfold Sector.loF
    rw [ite_eq_left ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩]
  · have hw₀ : w₀ ∈ loOff := ⟨by linarith, hre, him₁, him₂⟩
    refine (s.differentiableAt_loOffP .F hw₀ q x v).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_loOff.mem_nhds hw₀] with w hw
    rw [s.loF_eq_loOffP hw.1.le hw.2.2.1.le hw.2.2.2.le]

end LoFamily

/-! ### Section 4D: the junction of the `hi` and `lo` operators

For `τ` in the junction box `1/10 < Re τ < 2/5, 11/10 < Im τ < 7/5`, moving the horizontal
segments of the rectangular operator of `Φ_s` from height `1` to height `3/2` crosses the simple
pole of `g3(·, w - 1)` at `w = τ` (residue `-e^{πiτr²}/(πi)`), while `g3(·, w + 1)` only has the
removable point `w = τ - 1`. Hence `T_1 - T_{3/2} = e^{πiτr²}`. -/

section Junction

/-- For `Im τ ≥ 11/10`, every orbit point of `τ` with imaginary part `> 10/11` is an integer
translate of `τ`. -/
private lemma orbit_hi_eq_vadd {τ : ℍ} (hτ : 11 / 10 ≤ τ.im) (γ : SL(2, ℤ))
    (hw : 10 / 11 < (γ • τ).im) : ∃ m : ℤ, γ • τ = (m : ℝ) +ᵥ τ := by
  obtain ⟨hDpos, _, him⟩ := sl2z_re_im_eq γ τ
  by_cases hc : γ 1 0 = 0
  · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
    rw [hc, mul_zero, sub_zero] at hdet
    have hd_cases : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
    refine ⟨γ 0 1 * γ 1 1, ?_⟩
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
    rcases hd_cases with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> simp [ha, hd, hc] <;> ring
  · exfalso
    rw [him] at hw
    have hc2 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [Int.one_le_abs hc, sq_abs (γ 1 0)]
      exact_mod_cast h1
    have hDge : τ.im ^ 2 ≤
        ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
      nlinarith [sq_nonneg ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)), sq_pos_of_pos τ.im_pos]
    have hle : τ.im / (((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2) ≤
        1 / τ.im := by
      rw [div_le_div_iff₀ hDpos τ.im_pos]; nlinarith
    have hinv : 1 / τ.im ≤ 10 / 11 := by rw [div_le_iff₀ τ.im_pos]; linarith
    linarith

/-- The junction box. -/
private def junctionBox : Set ℂ :=
  {w | 1 / 10 < w.re ∧ w.re < 2 / 5 ∧ 11 / 10 < w.im ∧ w.im < 7 / 5}

/-- In the strip `m - 1/20 < Re z < m + 21/20`, `Im z > 10/11`, the only orbit point of a
junction-box `τ` is `τ + m`. -/
private lemma junction_orbit {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {z : ℍ} (hz : 10 / 11 < z.im)
    (m : ℤ) (hlo : (m : ℝ) - 1 / 20 < z.re) (hhi : z.re < m + 21 / 20) {γ : SL(2, ℤ)}
    (heq : z = γ • τ) : z = (m : ℝ) +ᵥ τ := by
  obtain ⟨h1, h2, h3, -⟩ := hτ
  obtain ⟨n, hn⟩ := orbit_hi_eq_vadd (τ := τ) (by simpa using h3.le) γ (by rwa [← heq])
  rw [hn] at heq
  have hre : z.re = (n : ℝ) + τ.re := by rw [heq]; simp
  have hτre : τ.re = (τ : ℂ).re := rfl
  rw [hre] at hlo hhi
  rw [← hτre] at h1 h2
  have hn1 : (m : ℝ) - 1 < n := by linarith
  have hn2 : (n : ℝ) < m + 1 := by linarith
  have hn1' : m - 1 < n := by exact_mod_cast hn1
  have hn2' : n < m + 1 := by exact_mod_cast hn2
  have : n = m := by omega
  rwa [this] at heq

private lemma isOpen_junctionStrip (a b : ℝ) :
    IsOpen {w : ℂ | a < w.re ∧ w.re < b ∧ 21 / 22 < w.im} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im))

private lemma hasDerivAt_gaussExp (r2 : ℝ) (τ : ℂ) :
    HasDerivAt (fun w : ℂ => cexp (π * I * w * (r2 : ℂ)))
      (cexp (π * I * τ * (r2 : ℂ)) * (π * I * 1 * (r2 : ℂ))) τ :=
  (((hasDerivAt_id' τ).const_mul (π * I)).mul_const (r2 : ℂ)).cexp

/-- The right junction rectangle `[0, 1] × [1, 3/2]`: `g3(τ, w - 1) e^{πiwr²}` has a simple pole
at `w = τ` with residue `-e^{πiτr²}/(πi)`. -/
private lemma Sector.junction_rectR (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    (r2 : ℝ) :
    -ThorRVal 1 (s.g3P .F τ) r2 + ThorRVal (3 / 2) (s.g3P .F τ) r2 +
        I * (∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) =
      -2 * cexp (π * I * (τ : ℂ) * (r2 : ℂ)) := by
  let E : ℂ → ℂ := fun w => cexp (π * I * w * (r2 : ℂ))
  let f : ℂ → ℂ := fun w => s.g3 τ (ofComplex (w - 1)) * E w
  let V : Set ℂ := {w : ℂ | -1 / 20 < w.re ∧ w.re < 21 / 20 ∧ 21 / 22 < w.im}
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτim : 1 < τ.im := by have : τ.im = (τ : ℂ).im := rfl; linarith
  have hE4 := E₄_ne_zero_of_im_gt_one hτim
  have hE6 := E₆_ne_zero_of_im_gt_one hτim
  have hsub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (1 : ℝ) (3 / 2) ⊆ V := by
    rintro w ⟨⟨hw1, hw2⟩, ⟨hw3, -⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ f (V \ {(τ : ℂ)}) := by
    rintro w ⟨⟨hw1, hw2, hw3⟩, hwτ⟩
    have hz0 : 0 < (w - 1).im := by simp; linarith
    let z : ℍ := ⟨w - 1, hz0⟩
    have hd := s.differentiableAt_g3P_z .F (τ := τ) (z := z) fun γ heq => by
      have heq' : z = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
      have h := junction_orbit hτ (z := z) (by simp [z]; linarith) (-1)
        (by simp [z]; linarith) (by simp [z]; linarith) heq'
      have hc := congrArg UpperHalfPlane.coe h
      simp only [UpperHalfPlane.coe_vadd, z] at hc
      exact hwτ (by simp only [Set.mem_singleton_iff]; push_cast at hc; linear_combination hc)
    have hd' : DifferentiableAt ℂ (fun w => s.g3 τ (ofComplex (w - 1))) w :=
      DifferentiableAt.comp (g := fun u => s.g3P .F τ (ofComplex u)) w hd
        (differentiableAt_id.sub_const 1)
    exact (hd'.mul (by fun_prop : DifferentiableAt ℂ E w)).differentiableWithinAt
  have hres : ∃ L : ℂ, Tendsto (fun w => f w - ((-1 / (π * I)) * E τ) / (w - τ))
      (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
    obtain ⟨L, hL⟩ := s.exists_tendsto_g3_sub_pole_pm_one hE4 hE6 (-1) (Or.inr rfl)
    have hmap : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (τ : ℂ))
        (𝓝[≠] ((τ : ℂ) + ((-1 : ℤ) : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuous_sub_right (1 : ℂ)).tendsto (τ : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
        convert this using 2
        push_cast; ring
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        simp only [Set.mem_singleton_iff] at h ⊢
        push_cast at h
        linear_combination h
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_gaussExp r2 (τ : ℂ))
    have hEc : Tendsto E (𝓝[≠] (τ : ℂ)) (𝓝 (E τ)) :=
      ((by fun_prop : Continuous E).tendsto _).mono_left nhdsWithin_le_nhds
    refine ⟨_, ((hEc.mul (hL.comp hmap)).add (hslope.const_mul (-1 / (π * I)))).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - τ ≠ 0 := sub_ne_zero.mpr hw
    have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
    simp only [Function.comp, slope_def_field, f, E]
    push_cast
    field_simp
    linear_combination cexp (↑π * I * w * ↑r2) * mul_inv_cancel₀ hw'
  have hrect := integral_boundary_rect_eq_residue_of_simple_pole (a := 0) (b := 1) (y₁ := 1)
    (y₂ := 3 / 2) (V := V) (f := f) (by linarith) (by linarith) (by linarith) (by linarith)
    (isOpen_junctionStrip _ _) hsub hdiff hres
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hR : 2 * π * I * ((-1 / (π * I)) * E τ) = -2 * cexp (π * I * (τ : ℂ) * (r2 : ℂ)) := by
    simp only [E]; field_simp
  rw [hR] at hrect
  have hhor : ∀ Y : ℝ,
      ThorRVal Y (s.g3P .F τ) r2 = -∫ x in (0 : ℝ)..1, f ((x : ℂ) + (Y : ℂ) * I) := by
    intro Y
    unfold ThorRVal
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, E]
    rw [show ((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I = (x : ℂ) + (Y : ℂ) * I - 1 by push_cast; ring]
    rfl
  have hv1 : ∫ y in (1 : ℝ)..(3 / 2), f (((1 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_one, add_sub_cancel_left]
    rfl
  have hv0 : ∫ y in (1 : ℝ)..(3 / 2), f (((0 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_zero, zero_add]
    rw [sub_eq_neg_add]
    rfl
  rw [hhor, hhor, ← hv1, ← hv0]
  linear_combination hrect

/-- The left junction rectangle `[-1, 0] × [1, 3/2]`: `g3(τ, w + 1) e^{πiwr²}` only has the
removable point `w = τ - 1` there, so its boundary integral vanishes. -/
private lemma Sector.junction_rectL (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    (r2 : ℝ) :
    ThorLVal 1 (s.g3P .F τ) r2 - ThorLVal (3 / 2) (s.g3P .F τ) r2 +
        I * (∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) = 0 := by
  let E : ℂ → ℂ := fun w => cexp (π * I * w * (r2 : ℂ))
  let f : ℂ → ℂ := fun w => s.g3 τ (ofComplex (w + 1)) * E w
  let V : Set ℂ := {w : ℂ | -21 / 20 < w.re ∧ w.re < 1 / 20 ∧ 21 / 22 < w.im}
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτim : 1 < τ.im := by have : τ.im = (τ : ℂ).im := rfl; linarith
  have hE4 := E₄_ne_zero_of_im_gt_one hτim
  have hE6 := E₆_ne_zero_of_im_gt_one hτim
  have hsub : Set.Icc (-1 : ℝ) 0 ×ℂ Set.Icc (1 : ℝ) (3 / 2) ⊆ V := by
    rintro w ⟨⟨hw1, hw2⟩, ⟨hw3, -⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ f (V \ {(τ : ℂ) - 1}) := by
    rintro w ⟨⟨hw1, hw2, hw3⟩, hwτ⟩
    have hz0 : 0 < (w + 1).im := by simp; linarith
    let z : ℍ := ⟨w + 1, hz0⟩
    have hd := s.differentiableAt_g3P_z .F (τ := τ) (z := z) fun γ heq => by
      have heq' : z = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
      have h := junction_orbit hτ (z := z) (by simp [z]; linarith) 0
        (by simp [z]; linarith) (by simp [z]; linarith) heq'
      have hc := congrArg UpperHalfPlane.coe h
      simp only [UpperHalfPlane.coe_vadd, z] at hc
      exact hwτ (by simp only [Set.mem_singleton_iff]; push_cast at hc; linear_combination hc)
    have hd' : DifferentiableAt ℂ (fun w => s.g3 τ (ofComplex (w + 1))) w :=
      DifferentiableAt.comp (g := fun u => s.g3P .F τ (ofComplex u)) w hd
        (differentiableAt_id.add_const 1)
    exact (hd'.mul (by fun_prop : DifferentiableAt ℂ E w)).differentiableWithinAt
  have hres : ∃ L : ℂ, Tendsto (fun w => f w - 0 / (w - ((τ : ℂ) - 1)))
      (𝓝[≠] ((τ : ℂ) - 1)) (𝓝 L) := by
    obtain ⟨L, hL⟩ := s.exists_tendsto_g3_at_self hE4 hE6
    have hmap : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] ((τ : ℂ) - 1)) (𝓝[≠] (τ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (((continuous_id.add continuous_const : Continuous fun w : ℂ => w + 1)).tendsto
          ((τ : ℂ) - 1)).mono_left
          (nhdsWithin_le_nhds (s := {(τ : ℂ) - 1}ᶜ))
        convert this using 2 <;> simp
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        simp only [Set.mem_singleton_iff] at h ⊢
        linear_combination h
    have hEc : Tendsto E (𝓝[≠] ((τ : ℂ) - 1)) (𝓝 (E ((τ : ℂ) - 1))) :=
      ((by fun_prop : Continuous E).tendsto _).mono_left nhdsWithin_le_nhds
    refine ⟨_, ((hL.comp hmap).mul hEc).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [f]
  have hrect := integral_boundary_rect_eq_residue_of_simple_pole (a := -1) (b := 0) (y₁ := 1)
    (y₂ := 3 / 2) (V := V) (f := f) (by rw [Complex.sub_re, Complex.one_re]; linarith)
    (by rw [Complex.sub_re, Complex.one_re]; linarith)
    (by rw [Complex.sub_im, Complex.one_im]; linarith)
    (by rw [Complex.sub_im, Complex.one_im]; linarith) (isOpen_junctionStrip _ _) hsub hdiff hres
  rw [mul_zero] at hrect
  have hhor : ∀ Y : ℝ,
      ThorLVal Y (s.g3P .F τ) r2 = ∫ x in (-1 : ℝ)..0, f ((x : ℂ) + (Y : ℂ) * I) := by
    intro Y
    unfold ThorLVal
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, E]
    rw [show ((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I = (x : ℂ) + (Y : ℂ) * I + 1 by push_cast; ring]
    rfl
  have hv0 : ∫ y in (1 : ℝ)..(3 / 2), f (((0 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_zero, zero_add]
    rw [add_comm]
    rfl
  have hv1 : ∫ y in (1 : ℝ)..(3 / 2), f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_neg, Complex.ofReal_one, neg_add_cancel_comm]
    rfl
  rw [hhor, hhor, ← hv0, ← hv1]
  linear_combination hrect

/-- The vertical lines `Re w ∈ ℤ`, `Im w ≥ 1` are `S`-orbit-disjoint from a junction-box `τ`. -/
private lemma junction_int_line_disjoint {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {z : ℍ}
    (hz : 1 ≤ z.im) (m : ℤ) (hm : z.re = m) (γ : SL(2, ℤ)) : ModularGroup.S • z ≠ γ • τ := by
  intro heq
  have heq' : z = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  obtain ⟨h1, h2, h3, -⟩ := hτ
  have hτim : τ.im = (τ : ℂ).im := rfl
  obtain ⟨n, hn⟩ := orbit_hi_eq_vadd (τ := τ) (by linarith) _ (by rw [← heq']; linarith)
  rw [hn] at heq'
  have hre : z.re = n + τ.re := by rw [heq']; simp
  have hτre : τ.re = (τ : ℂ).re := rfl
  have a1 : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by push_cast; linarith
  have a2 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; linarith
  have b1 : (0 : ℤ) < m - n := by exact_mod_cast a1
  have b2 : m - n < 1 := by exact_mod_cast a2
  omega

private lemma Sector.continuousOn_g3_junction_line (s : Sector) {τ : ℍ}
    (hτ : (τ : ℂ) ∈ junctionBox) (m : ℤ) :
    ContinuousOn (fun y : ℝ => s.g3P .F τ (ofComplex ((m : ℂ) + (y : ℂ) * I)))
      (Set.Icc 1 (3 / 2)) := by
  intro y hy
  have hy0 : 0 < ((m : ℂ) + (y : ℂ) * I).im := by simp; linarith [hy.1]
  let z : ℍ := ⟨(m : ℂ) + (y : ℂ) * I, hy0⟩
  have hd := s.differentiableAt_g3P_z .F (τ := τ) (z := z)
    (junction_int_line_disjoint hτ (by simp [z]; linarith [hy.1]) m (by simp [z]))
  exact (hd.continuousAt.comp_of_eq
    (by fun_prop : Continuous fun y : ℝ => (m : ℂ) + (y : ℂ) * I).continuousAt
      rfl).continuousWithinAt

/-- **Junction identity.** On the junction box, `T_1(Φ_s) - T_{3/2}(Φ_s) = e^{πiτr²}`. -/
private lemma Sector.trect_one_sub_three_halves (s : Sector) {τ : ℍ}
    (hτ : (τ : ℂ) ∈ junctionBox) {r2 : ℝ} (hr2 : 0 ≤ r2) :
    TrectVal s 1 (s.kerP .F τ) (s.g3P .F τ) r2 -
        TrectVal s (3 / 2) (s.kerP .F τ) (s.g3P .F τ) r2 =
      cexp (π * I * (τ : ℂ) * (r2 : ℂ)) := by
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτre : τ.re = (τ : ℂ).re := rfl
  have hτim : τ.im = (τ : ℂ).im := rfl
  have hr1 : 1 / 25 ≤ |τ.re| := by rw [abs_of_pos (by linarith)]; linarith
  have hr2' : |τ.re| ≤ 7 / 8 := by rw [abs_of_pos (by linarith)]; linarith
  have hi1 : 7 / 10 ≤ τ.im := by linarith
  have hi2 : τ.im ≤ 7 / 5 := by linarith
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_lo_phi_on_ray
  have hbd' : ∀ a : ℝ, 2 / 3 ≤ a → ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi a)),
      ‖s.kerP .F τ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) := by
    intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : a < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    exact hbd τ hr1 hr2' hi1 hi2 u hu0 (by linarith)
  have hint_v : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP .F τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi (3 / 2 : ℝ)⁻¹) volume :=
    integrableOn_vert_integrand (C := C) (by norm_num) hr2
      (s.aestronglyMeasurable_kerP_ray_off .F hr1 hr2' hi1 (by norm_num)) (hbd' _ (by norm_num))
  have hint_u := (integrableOn_ray_integrands (C := C) hr2
    (s.aestronglyMeasurable_kerP_ray_off .F hr1 hr2' hi1 one_pos) (hbd' 1 (by norm_num))).2
  have hEc : Continuous fun y : ℝ => cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by fun_prop
  have hL := ((s.continuousOn_g3_junction_line hτ 1).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hR := ((s.continuousOn_g3_junction_line hτ (-1)).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have h0 := ((s.continuousOn_g3_junction_line hτ 0).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, zero_add] at hL hR h0
  have key := TrectVal_sub_eq_of_rect_integrals s (Y₁ := 1) (Y₂ := 3 / 2) one_pos (by norm_num)
    (φ := s.kerP .F τ) (g3 := s.g3P .F τ) (r2 := r2) (resL := 0)
    (resR := -2 * cexp (π * I * (τ : ℂ) * (r2 : ℂ))) (s.g3P_def .F τ) (s.g3P_second_diff .F τ)
    hint_v hint_u hL hR h0 (s.junction_rectL hτ r2) (s.junction_rectR hτ r2)
  rw [key]
  ring

end Junction

/-! ### Section 4E: the glued family `F_s` on `{Im τ > 7/10}` -/

section Glue

/-- `TrectVal` is linear in the kernel pair `(φ, g3)`, given integrability of the pieces. -/
private lemma TrectVal_add_mul (s : Sector) {Y : ℝ} {φ₁ φ₂ g₁ g₂ : ℍ → ℂ} (c : ℂ) (r2 : ℝ)
    (hv₁ : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * φ₁ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y⁻¹) volume)
    (hv₂ : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * φ₂ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y⁻¹) volume)
    (hu₁ : IntegrableOn (fun t : ℝ => φ₁ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi Y) volume)
    (hu₂ : IntegrableOn (fun t : ℝ => φ₂ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi Y) volume)
    (hL₁ : IntervalIntegrable (fun x : ℝ => g₁ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) volume (-1) 0)
    (hL₂ : IntervalIntegrable (fun x : ℝ => g₂ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) volume (-1) 0)
    (hR₁ : IntervalIntegrable (fun x : ℝ => g₁ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) volume 0 1)
    (hR₂ : IntervalIntegrable (fun x : ℝ => g₂ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
      cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) volume 0 1) :
    TrectVal s Y (fun z => φ₁ z + c * φ₂ z) (fun z => g₁ z + c * g₂ z) r2 =
      TrectVal s Y φ₁ g₁ r2 + c * TrectVal s Y φ₂ g₂ r2 := by
  have eV : TvertVal s Y (fun z => φ₁ z + c * φ₂ z) r2 =
      TvertVal s Y φ₁ r2 + c * TvertVal s Y φ₂ r2 := by
    have h : ∀ u : ℝ, ((u : ℂ) ^ 4)⁻¹ * (φ₁ (ofComplex (I * (u : ℂ))) +
        c * φ₂ (ofComplex (I * (u : ℂ)))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) =
        ((u : ℂ) ^ 4)⁻¹ * φ₁ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) +
          c * (((u : ℂ) ^ 4)⁻¹ * φ₂ (ofComplex (I * (u : ℂ))) *
            cexp (-π * (r2 : ℂ) / (u : ℂ))) := fun u => by ring
    simp only [TvertVal, h]
    rw [integral_add hv₁ (hv₂.const_mul c), integral_const_mul]
    ring
  have eU : TupVal Y (fun z => φ₁ z + c * φ₂ z) r2 = TupVal Y φ₁ r2 + c * TupVal Y φ₂ r2 := by
    have h : ∀ t : ℝ, (φ₁ (ofComplex (I * (t : ℂ))) + c * φ₂ (ofComplex (I * (t : ℂ)))) *
        cexp (-π * (t : ℂ) * (r2 : ℂ)) =
        φ₁ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)) +
          c * (φ₂ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) := fun t => by ring
    simp only [TupVal, h]
    rw [integral_add hu₁ (hu₂.const_mul c), integral_const_mul]
    ring
  have eL : ThorLVal Y (fun z => g₁ z + c * g₂ z) r2 =
      ThorLVal Y g₁ r2 + c * ThorLVal Y g₂ r2 := by
    have h : ∀ x : ℝ, (g₁ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) +
        c * g₂ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I))) *
          cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ)) =
        g₁ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
            cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ)) +
          c * (g₂ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
            cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) := fun x => by ring
    simp only [ThorLVal, h]
    rw [intervalIntegral.integral_add hL₁ (hL₂.const_mul c), intervalIntegral.integral_const_mul]
  have eR : ThorRVal Y (fun z => g₁ z + c * g₂ z) r2 =
      ThorRVal Y g₁ r2 + c * ThorRVal Y g₂ r2 := by
    have h : ∀ x : ℝ, (g₁ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) +
        c * g₂ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I))) *
          cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ)) =
        g₁ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
            cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ)) +
          c * (g₂ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
            cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) := fun x => by ring
    simp only [ThorRVal, h]
    rw [intervalIntegral.integral_add hR₁ (hR₂.const_mul c), intervalIntegral.integral_const_mul]
    ring
  simp only [TrectVal, TraysVal, eV, eL, eR, eU]
  ring

private lemma Sector.continuous_g3P_line_one (s : Sector) (p : Part) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : ℝ => s.g3P p τ (ofComplex (((f x : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let z : ℍ := ⟨((f x : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hd := s.differentiableAt_g3P_z p (τ := τ) (z := z)
    (S_line_one_orbit_disjoint him (by simp [z]))
  exact hd.continuousAt.comp_of_eq
    ((Complex.continuous_ofReal.comp hf).add continuous_const).continuousAt rfl

/-- The `hi` family of the full kernel: `F_hi = A_hi + πiτ B_hi`. -/
private def Sector.hiF (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  s.hiP .A τ + (π * I * τ) • s.hiP .B τ

private lemma Sector.hiF_apply (s : Sector) {τ : ℂ} (him : 11 / 10 ≤ τ.im) (x : E8) :
    s.hiF τ x =
      TrectVal s 1 (s.kerP .F (ofComplex τ)) (s.g3P .F (ofComplex τ)) (‖x‖ ^ 2) := by
  have h0 : 0 < τ.im := by linarith
  have hc : ((ofComplex τ : ℍ) : ℂ) = τ := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]
  have him' : 11 / 10 ≤ (ofComplex τ).im := by rw [(ofComplex_re_im h0).2]; exact him
  simp only [Sector.hiF, add_apply, smul_apply, smul_eq_mul,
    s.hiP_apply (p := .A) (by decide) him x, s.hiP_apply (p := .B) (by decide) him x]
  set τ' : ℍ := ofComplex τ
  have hφ : s.kerP .F τ' = fun z => s.kerP .A τ' z + (π * I * τ) * s.kerP .B τ' z :=
    funext fun z => by rw [← hc]; exact s.phi_eq τ' z
  have hg : s.g3P .F τ' = fun z => s.g3P .A τ' z + (π * I * τ) * s.g3P .B τ' z :=
    funext fun z => by rw [← hc]; exact s.g3_eq τ' z
  have hr2 : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
  have hint : ∀ p : Part, p ≠ .F →
      IntegrableOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ' (ofComplex (I * (u : ℂ))) *
        cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) (Set.Ioi 1) volume ∧
      IntegrableOn (fun t : ℝ => s.kerP p τ' (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) (Set.Ioi 1) volume := by
    intro p hp
    obtain ⟨C, hC, hbd⟩ := s.exists_bound_hi_on_ray_AB hp
    have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ τ'.im :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    exact integrableOn_ray_integrands (C := C) hr2 (s.aestronglyMeasurable_kerP_ray p him') (by
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      exact hbd τ' him' u hu0 hu1 (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu))
  have hEc : Continuous fun x' : ℝ =>
      cexp (π * I * ((x' : ℂ) + ((1 : ℝ) : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hL : ∀ p : Part, IntervalIntegrable (fun x' : ℝ =>
      s.g3P p τ' (ofComplex (((x' + 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) *
        cexp (π * I * ((x' : ℂ) + ((1 : ℝ) : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) volume (-1) 0 :=
    fun p => ((s.continuous_g3P_line_one p him'
      (continuous_id.add continuous_const)).mul hEc).intervalIntegrable _ _
  have hR : ∀ p : Part, IntervalIntegrable (fun x' : ℝ =>
      s.g3P p τ' (ofComplex (((x' - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) *
        cexp (π * I * ((x' : ℂ) + ((1 : ℝ) : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) volume 0 1 :=
    fun p => ((s.continuous_g3P_line_one p him'
      (continuous_id.sub continuous_const)).mul hEc).intervalIntegrable _ _
  have hA := hint .A (by decide)
  have hB := hint .B (by decide)
  rw [inv_one.symm] at hA hB
  rw [hφ, hg, TrectVal_add_mul s _ _ hA.1 hB.1 (by simpa using hA.2) (by simpa using hB.2)
    (hL .A) (hL .B) (hR .A) (hR .B)]

/-- The `hi` family of `Φ_s` is holomorphic on `{Im τ > 11/10}`. -/
private lemma Sector.differentiableAt_hiF (s : Sector) {w₀ : ℂ} (him : 11 / 10 < w₀.im)
    (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.hiF w) x v) w₀ := by
  simp only [Sector.hiF, iteratedFDeriv_schwartz_add, iteratedFDeriv_schwartz_smul]
  exact (s.differentiableAt_hiP (p := .A) (by decide) him q x v).add
    ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) * I * w) w₀).mul
      (s.differentiableAt_hiP (p := .B) (by decide) him q x v))

/-- The `lo` family plus the Gaussian, `F_lo = T_{3/2}(Φ_s) + e^{πiτ‖x‖²}`. -/
private def Sector.loFG (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  s.loF τ + gaussianComplexSchwartz (ofComplex τ)

private lemma Sector.differentiableAt_loFG (s : Sector) {w₀ : ℂ} (hre : |w₀.re| < 7 / 8)
    (him₁ : 7 / 10 < w₀.im) (him₂ : w₀.im < 7 / 5) (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (s.loFG w) x v) w₀ := by
  simp only [Sector.loFG, iteratedFDeriv_schwartz_add]
  have h0 : 0 < w₀.im := by linarith
  have hg := differentiableAt_iteratedFDeriv_gaussianComplex q x v (ofComplex w₀)
  rw [show ((ofComplex w₀ : ℍ) : ℂ) = w₀ by rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]]
    at hg
  exact (s.differentiableAt_loF hre him₁ him₂ q x v).add hg

/-- **Gluing.** On `|Re τ| < 7/8, 11/10 < Im τ < 7/5` the `hi` and `lo` families of `Φ_s`
agree: `T_1(Φ_s) = T_{3/2}(Φ_s) + e^{πiτ‖x‖²}`. -/
private lemma Sector.hiF_eq_loFG (s : Sector) {τ : ℂ} (hre : |τ.re| < 7 / 8)
    (him1 : 11 / 10 < τ.im) (him2 : τ.im < 7 / 5) : s.hiF τ = s.loFG τ := by
  ext x
  have hd : ∀ {F : ℂ → 𝓢(E8, ℂ)} {w : ℂ},
      DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ 0 (F w) x (fun _ => 0)) w →
        DifferentiableAt ℂ (fun w => F w x) w := fun h => by
    simpa only [iteratedFDeriv_zero_apply] using h
  have hΩ : ∀ w ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (11 / 10 : ℝ) (7 / 5),
      |w.re| < 7 / 8 ∧ 11 / 10 < w.im ∧ w.im < 7 / 5 := by
    rintro w ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨abs_lt.mpr ⟨by linarith, h2⟩, h3, h4⟩
  have key := eqOn_of_differentiableOn_reProdIm (a := -7 / 8) (b := 7 / 8) (y₁ := 11 / 10)
    (y₂ := 7 / 5) (a' := 1 / 10) (b' := 2 / 5) (y₁' := 11 / 10) (y₂' := 7 / 5)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
    (f := fun w => s.hiF w x) (g := fun w => s.loFG w x)
    (fun w hw => (hd (s.differentiableAt_hiF (hΩ w hw).2.1 0 x _)).differentiableWithinAt)
    (fun w hw => (hd (s.differentiableAt_loFG (hΩ w hw).1 (by linarith [(hΩ w hw).2.1])
      (hΩ w hw).2.2 0 x _)).differentiableWithinAt)
    (by
      rintro w ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have h0 : 0 < w.im := by linarith
      have hc : ((ofComplex w : ℍ) : ℂ) = w := by
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]
      have hab : |w.re| = w.re := abs_of_pos (by linarith)
      simp only [Sector.loFG, add_apply, gaussianComplexSchwartz_apply]
      rw [s.hiF_apply h3.le, s.loF_apply_off (by rw [hab]; linarith) (by rw [hab]; linarith)
        (by linarith) h4.le, hc]
      have hj := s.trect_one_sub_three_halves (τ := ofComplex w) (by
        rw [hc]; exact ⟨h1, h2, h3, h4⟩) (r2 := ‖x‖ ^ 2) (by positivity)
      rw [hc] at hj
      linear_combination hj)
  exact key ⟨⟨by linarith [(abs_lt.mp hre).1], (abs_lt.mp hre).2⟩, ⟨him1, him2⟩⟩

end Glue

/-! ### Section 4F: the `B` family on the band `7/10 < Im τ ≤ 11/10`

The kernel `B_s` is `1`-periodic in `τ` but, unlike `Φ_s`, it has a pole at `z = S • τ`. So the
`lo` operators of `B_s` alone do not glue across the imaginary axis. Instead the true `B` family
is read off from `F(τ + 1) - F(τ) = πi B(τ)`: on the off-axis box,
`T_{3/2}(Φ_s)(τ + 1) = T_{3/2}(Φ_s)(τ) + πi T_{3/2}(B_s)(τ)`, and the Gaussian contributes the
correction `(πi)⁻¹ (e(τ + 1) - e(τ))`. -/

section BandFamily

/-- `TrectVal` only sees `φ` on the ray `i u` (`u > 0`) and `g3` on the line `Im w = Y`. -/
private lemma TrectVal_congr (s : Sector) {Y : ℝ} (hY : 0 < Y) {φ φ' g3 g3' : ℍ → ℂ} (r2 : ℝ)
    (hφ : ∀ u : ℝ, 0 < u → φ (ofComplex (I * (u : ℂ))) = φ' (ofComplex (I * (u : ℂ))))
    (hg : ∀ z : ℂ, z.im = Y → g3 (ofComplex z) = g3' (ofComplex z)) :
    TrectVal s Y φ g3 r2 = TrectVal s Y φ' g3' r2 := by
  have h1 : (∫ u in Set.Ioi Y⁻¹,
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ))) =
      ∫ u in Set.Ioi Y⁻¹,
      ((u : ℂ) ^ 4)⁻¹ * φ' (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [hφ u (lt_trans (inv_pos.mpr hY) hu)]
  have h3 : (∫ t in Set.Ioi Y,
      φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) =
      ∫ t in Set.Ioi Y, φ' (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [hφ u (lt_trans hY hu)]
  have hL : ThorLVal Y g3 r2 = ThorLVal Y g3' r2 := by
    unfold ThorLVal
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hg _ (by simp)]
  have hR : ThorRVal Y g3 r2 = ThorRVal Y g3' r2 := by
    unfold ThorRVal
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hg _ (by simp)]
  unfold TrectVal TraysVal TvertVal TupVal
  rw [h1, h3, hL, hR]

/-- Integrability of the upper-ray integrand on `(a, ∞)`, `a > 0`, from exponential decay. -/
private lemma integrableOn_up_integrand {φ : ℍ → ℂ} {a C r2 : ℝ} (hr2 : 0 ≤ r2)
    (hmeas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi a)))
    (hbd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi a)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (Set.Ioi a) volume := by
  have hexp : IntegrableOn (fun u : ℝ => C * Real.exp (-π * u)) (Set.Ioi a) volume :=
    (exp_neg_integrableOn_Ioi a Real.pi_pos).const_mul C
  have hm2 : Measurable fun u : ℝ => cexp (-π * (u : ℂ) * (r2 : ℂ)) := by fun_prop
  refine hexp.mono' (hmeas.mul hm2.aestronglyMeasurable) ?_
  filter_upwards [hbd, ae_restrict_mem measurableSet_Ioi] with u hu hu1
  have hu0 : (0 : ℝ) < u := lt_trans ha hu1
  rw [norm_mul, Complex.norm_exp]
  have h2 : Real.exp (-π * (u : ℂ) * (r2 : ℂ)).re ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (-π * (u : ℂ) * (r2 : ℂ)).re = -π * u * r2 := by
      rw [show (-π * (u : ℂ) * (r2 : ℂ)) = ((-π * u * r2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    rw [this]
    have := Real.pi_pos
    nlinarith [mul_nonneg hu0.le hr2]
  calc ‖φ (ofComplex (I * (u : ℂ)))‖ * Real.exp (-π * (u : ℂ) * (r2 : ℂ)).re
      ≤ ‖φ (ofComplex (I * (u : ℂ)))‖ * 1 := by gcongr
    _ ≤ C * Real.exp (-π * u) := by rw [mul_one]; exact hu

private lemma Sector.continuous_g3P_line_three_halves (s : Sector) (p : Part) {τ : ℍ}
    (him1 : 7 / 10 ≤ τ.im) (him2 : τ.im ≤ 7 / 5) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : ℝ => s.g3P p τ (ofComplex (((f x : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let z : ℍ := ⟨((f x : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I, by simp⟩
  have hd := s.differentiableAt_g3P_z p (τ := τ) (z := z)
    (S_line_three_halves_orbit_disjoint him1 him2 (by simp [z]))
  exact hd.continuousAt.comp_of_eq
    ((Complex.continuous_ofReal.comp hf).add continuous_const).continuousAt rfl

/-- The closed off-axis `lo` box. -/
private def InLoOff (τ : ℂ) : Prop :=
  1 / 25 ≤ |τ.re| ∧ |τ.re| ≤ 7 / 8 ∧ 7 / 10 ≤ τ.im ∧ τ.im ≤ 7 / 5

/-- The off-axis `lo` family of `B_s` is `1`-periodic. -/
private lemma Sector.loOffP_B_add_one (s : Sector) {τ : ℂ} (h : InLoOff τ)
    (h' : InLoOff (τ + 1)) : s.loOffP .B (τ + 1) = s.loOffP .B τ := by
  have hw0 : 0 < τ.im := by linarith [h.2.2.1]
  ext x
  rw [s.loOffP_apply .B h'.1 h'.2.1 h'.2.2.1 h'.2.2.2,
    s.loOffP_apply .B h.1 h.2.1 h.2.2.1 h.2.2.2, ofComplex_add_one hw0]
  refine TrectVal_congr s (by norm_num) _ (fun u _ => s.Bker_tau_vadd_one _ _) (fun z _ => ?_)
  rw [s.g3P_def, s.g3P_def]
  exact congrArg _ (s.Bker_tau_vadd_one _ _)

/-- **Shift law** of the off-axis `lo` family of `Φ_s`:
`T_{3/2}(Φ_s)(τ + 1) = T_{3/2}(Φ_s)(τ) + πi T_{3/2}(B_s)(τ)`. -/
private lemma Sector.loOffP_F_add_one (s : Sector) {τ : ℂ} (h : InLoOff τ)
    (h' : InLoOff (τ + 1)) :
    s.loOffP .F (τ + 1) = s.loOffP .F τ + (π * I) • s.loOffP .B τ := by
  have hw0 : 0 < τ.im := by linarith [h.2.2.1]
  obtain ⟨hr, hi⟩ := ofComplex_re_im hw0
  set τ' : ℍ := ofComplex τ
  have hr1 : 1 / 25 ≤ |τ'.re| := by rw [hr]; exact h.1
  have hr2 : |τ'.re| ≤ 7 / 8 := by rw [hr]; exact h.2.1
  have h1 : 7 / 10 ≤ τ'.im := by rw [hi]; exact h.2.2.1
  have h2 : τ'.im ≤ 7 / 5 := by rw [hi]; exact h.2.2.2
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [s.loOffP_apply .F h'.1 h'.2.1 h'.2.2.1 h'.2.2.2,
    s.loOffP_apply .F h.1 h.2.1 h.2.2.1 h.2.2.2, s.loOffP_apply .B h.1 h.2.1 h.2.2.1 h.2.2.2,
    ofComplex_add_one hw0]
  have hr2x : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
  rw [TrectVal_congr s (by norm_num) (φ' := fun z => s.kerP .F τ' z + (π * I) * s.kerP .B τ' z)
    (g3' := fun z => s.g3P .F τ' z + (π * I) * s.g3P .B τ' z) _
    (fun u hu => by
      rw [ofComplex_I_mul hu]
      exact s.phi_tau_vadd_one τ' _ (lo_ray_orbit_disjoint hr1 hr2 h1 hu))
    (fun z hz => by
      have hz0 : 0 < z.im := by rw [hz]; norm_num
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz0, s.g3P_def, s.g3P_def, s.g3P_def]
      change _ * _ * s.phi _ _ = _ * _ * s.phi _ _ + _ * (_ * _ * s.Bker _ _)
      rw [s.phi_tau_vadd_one τ' _
        (S_line_three_halves_orbit_disjoint h1 h2 (by simp [hz]))]
      ring)]
  obtain ⟨C₁, hC₁, hb₁⟩ := s.exists_bound_lo_kerP_on_ray .F
  obtain ⟨C₂, hC₂, hb₂⟩ := s.exists_bound_lo_kerP_on_ray .B
  have hv : ∀ p : Part, ∀ C : ℝ, (∀ τ : ℍ, 1 / 25 ≤ |τ.re| → |τ.re| ≤ 7 / 8 →
      7 / 10 ≤ τ.im → τ.im ≤ 7 / 5 → ∀ (t : ℝ) (ht : 0 < t), 2 / 3 ≤ t →
        ‖s.kerP p τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)) →
      IntegrableOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ' (ofComplex (I * (u : ℂ))) *
        cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) (Set.Ioi (3 / 2 : ℝ)⁻¹) volume ∧
      IntegrableOn (fun t : ℝ => s.kerP p τ' (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) (Set.Ioi (3 / 2 : ℝ)) volume := by
    intro p C hb
    have hbd : ∀ a : ℝ, 2 / 3 ≤ a → ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi a)),
        ‖s.kerP p τ' (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) := fun a ha => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : a < u := hu
      have hu0 : (0 : ℝ) < u := by linarith
      rw [ofComplex_I_mul hu0]
      exact hb τ' hr1 hr2 h1 h2 u hu0 (by linarith)
    refine ⟨integrableOn_vert_integrand (C := C) (by norm_num) hr2x
      (s.aestronglyMeasurable_kerP_ray_off p hr1 hr2 h1 (by norm_num))
      (hbd _ (by norm_num)), integrableOn_up_integrand hr2x
      (s.aestronglyMeasurable_kerP_ray_off p hr1 hr2 h1 (by norm_num))
      (hbd _ (by norm_num)) (by norm_num)⟩
  have hEc : Continuous fun x' : ℝ =>
      cexp (π * I * ((x' : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hL : ∀ p : Part, IntervalIntegrable (fun x' : ℝ =>
      s.g3P p τ' (ofComplex (((x' + 1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) *
        cexp (π * I * ((x' : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) volume (-1) 0 :=
    fun p => ((s.continuous_g3P_line_three_halves p h1 h2
      (continuous_id.add continuous_const)).mul hEc).intervalIntegrable _ _
  have hR : ∀ p : Part, IntervalIntegrable (fun x' : ℝ =>
      s.g3P p τ' (ofComplex (((x' - 1 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * I)) *
        cexp (π * I * ((x' : ℂ) + ((3 / 2 : ℝ) : ℂ) * I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) volume 0 1 :=
    fun p => ((s.continuous_g3P_line_three_halves p h1 h2
      (continuous_id.sub continuous_const)).mul hEc).intervalIntegrable _ _
  have hF := hv .F C₁ hb₁
  have hB := hv .B C₂ hb₂
  exact TrectVal_add_mul s _ _ hF.1 hB.1 hF.2 hB.2 (hL .F) (hL .B) (hR .F) (hR .B)

/-- Holomorphy of a Schwartz family at `w₀`, at the level of every `iteratedFDeriv` evaluation. -/
private def SchwartzHoloAt (F : ℂ → 𝓢(E8, ℂ)) (w₀ : ℂ) : Prop :=
  ∀ (q : ℕ) (x : E8) (v : Fin q → E8),
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w₀

private lemma SchwartzHoloAt.add {F G : ℂ → 𝓢(E8, ℂ)} {w₀ : ℂ} (hF : SchwartzHoloAt F w₀)
    (hG : SchwartzHoloAt G w₀) : SchwartzHoloAt (fun w => F w + G w) w₀ := fun q x v => by
  simp only [iteratedFDeriv_schwartz_add]
  exact (hF q x v).add (hG q x v)

private lemma SchwartzHoloAt.congr {F G : ℂ → 𝓢(E8, ℂ)} {w₀ : ℂ} (hF : SchwartzHoloAt F w₀)
    (h : F =ᶠ[𝓝 w₀] G) : SchwartzHoloAt G w₀ := fun q x v =>
  (hF q x v).congr_of_eventuallyEq (h.mono fun w hw => by simp only [hw])

/-- **Identity theorem for Schwartz families on boxes.** -/
private lemma schwartz_eqOn_box {a b y₁ y₂ a' b' y₁' y₂' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hy₁ : y₁ ≤ y₁') (hy₂ : y₂' ≤ y₂)
    (ha'b' : a' < b') (hy₁'y₂' : y₁' < y₂') {F G : ℂ → 𝓢(E8, ℂ)}
    (hF : ∀ w ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂, SchwartzHoloAt F w)
    (hG : ∀ w ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂, SchwartzHoloAt G w)
    (heq : ∀ w ∈ Set.Ioo a' b' ×ℂ Set.Ioo y₁' y₂', F w = G w) :
    ∀ w ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂, F w = G w := by
  intro w hw
  ext x
  have hd : ∀ {H : ℂ → 𝓢(E8, ℂ)} {w : ℂ}, SchwartzHoloAt H w →
      DifferentiableAt ℂ (fun w => H w x) w := fun h => by
    simpa only [iteratedFDeriv_zero_apply] using h 0 x (fun _ => 0)
  exact eqOn_of_differentiableOn_reProdIm ha hb hy₁ hy₂ ha'b' hy₁'y₂'
    (f := fun w => F w x) (g := fun w => G w x)
    (fun w hw => (hd (hF w hw)).differentiableWithinAt)
    (fun w hw => (hd (hG w hw)).differentiableWithinAt)
    (fun w hw => by simp only [heq w hw]) hw

/-- The Gaussian correction `(πi)⁻¹ (e(τ + 1) - e(τ))` of the `B` family. -/
private def corrB (τ : ℂ) : 𝓢(E8, ℂ) :=
  (π * I)⁻¹ • (gaussianComplexSchwartz (ofComplex (τ + 1)) - gaussianComplexSchwartz (ofComplex τ))

private lemma schwartzHoloAt_corrB {w₀ : ℂ} (h : 0 < w₀.im) : SchwartzHoloAt corrB w₀ := by
  intro q x v
  have hg : ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ (fun w : ℂ =>
      iteratedFDeriv ℝ q (gaussianComplexSchwartz (ofComplex (w + c))) x v) w₀ := by
    intro c hc
    have h1 : 0 < (w₀ + c).im := by simpa using h
    have hd := differentiableAt_iteratedFDeriv_gaussianComplex q x v (ofComplex (w₀ + c))
    rw [show ((ofComplex (w₀ + c) : ℍ) : ℂ) = w₀ + c by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h1]] at hd
    exact hd.comp w₀ (differentiableAt_id.add_const _)
  have h0 := hg 0 le_rfl
  have h1 := hg 1 zero_le_one
  simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one] at h0 h1
  simp only [corrB, iteratedFDeriv_schwartz_smul, iteratedFDeriv_schwartz_sub]
  exact (h1.sub h0).const_mul _

/-- The left `B` piece `T_{3/2}(B_s) + corrB` on `-7/8 < Re τ < -1/25`. -/
private def Sector.bandB1 (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) := s.loOffP .B τ + corrB τ

/-- The central `B` piece (detoured operator) on `|Re τ| < 2/25`. -/
private def Sector.bandB2 (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) := s.loNearP .B τ + corrB τ

/-- The right `B` piece `T_{3/2}(B_s) + corrB(τ - 1)` on `1/25 < Re τ < 7/8`. -/
private def Sector.bandB3 (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) := s.loOffP .B τ + corrB (τ - 1)

private lemma Sector.schwartzHoloAt_bandB1 (s : Sector) {w₀ : ℂ} (hw₀ : w₀ ∈ loOff) :
    SchwartzHoloAt s.bandB1 w₀ :=
  SchwartzHoloAt.add (fun q x v => s.differentiableAt_loOffP .B hw₀ q x v)
    (schwartzHoloAt_corrB (by linarith [hw₀.2.2.1]))

private lemma Sector.schwartzHoloAt_bandB2 (s : Sector) {w₀ : ℂ} (hre : |w₀.re| < 2 / 25)
    (him₁ : 7 / 10 < w₀.im) (him₂ : w₀.im < 7 / 5) : SchwartzHoloAt s.bandB2 w₀ :=
  SchwartzHoloAt.add (fun q x v => s.differentiableAt_loNearP .B hre him₁ him₂ q x v)
    (schwartzHoloAt_corrB (by linarith))

private lemma Sector.schwartzHoloAt_bandB3 (s : Sector) {w₀ : ℂ} (hw₀ : w₀ ∈ loOff) :
    SchwartzHoloAt s.bandB3 w₀ := by
  refine SchwartzHoloAt.add (fun q x v => s.differentiableAt_loOffP .B hw₀ q x v) ?_
  intro q x v
  have h1 : 0 < (w₀ - 1).im := by simp; linarith [hw₀.2.2.1]
  exact (schwartzHoloAt_corrB h1 q x v).comp w₀ (differentiableAt_id.sub_const _)

private lemma Sector.schwartzHoloAt_hiB (s : Sector) {w₀ : ℂ} (him : 11 / 10 < w₀.im) :
    SchwartzHoloAt (s.hiP .B) w₀ :=
  fun q x v => s.differentiableAt_hiP (p := .B) (by decide) him q x v

/-- On the top of the left box, `B_hi = T_{3/2}(B_s) + corrB`. -/
private lemma Sector.hiB_eq_bandB1_top (s : Sector) {τ : ℂ} (hre1 : -7 / 8 < τ.re)
    (hre2 : τ.re < -1 / 8) (him1 : 11 / 10 < τ.im) (him2 : τ.im < 7 / 5) :
    s.hiP .B τ = s.bandB1 τ := by
  have hτ : |τ.re| < 7 / 8 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hre1' : (τ + 1).re = τ.re + 1 := by simp
  have him1' : (τ + 1).im = τ.im := by simp
  have hτ1 : |(τ + 1).re| < 7 / 8 := by
    rw [hre1', abs_lt]; constructor <;> linarith
  have hoff : InLoOff τ :=
    ⟨by rw [abs_of_neg (by linarith)]; linarith, hτ.le, by linarith, him2.le⟩
  have hoff1 : InLoOff (τ + 1) :=
    ⟨by rw [hre1', abs_of_pos (by linarith)]; linarith, hτ1.le, by rw [him1']; linarith,
      by rw [him1']; linarith⟩
  have e0 := s.hiF_eq_loFG hτ him1 him2
  have e1 := s.hiF_eq_loFG hτ1 (by rw [him1']; exact him1) (by rw [him1']; exact him2)
  have hA := s.hiP_add_one (p := .A) (by decide) (w := τ) him1.le
  have hB := s.hiP_add_one (p := .B) (by decide) (w := τ) him1.le
  have hl0 := s.loF_eq_loOffP hoff.1 hoff.2.2.1 hoff.2.2.2
  have hl1 := s.loF_eq_loOffP hoff1.1 hoff1.2.2.1 hoff1.2.2.2
  have hsh := s.loOffP_F_add_one hoff hoff1
  ext x
  have e0x := congrArg (fun f : 𝓢(E8, ℂ) => f x) e0
  have e1x := congrArg (fun f : 𝓢(E8, ℂ) => f x) e1
  have hshx := congrArg (fun f : 𝓢(E8, ℂ) => f x) hsh
  simp only [Sector.hiF, Sector.loFG, hA, hB, hl0, hl1, add_apply, smul_apply,
    smul_eq_mul] at e0x e1x hshx
  simp only [Sector.bandB1, corrB, add_apply, smul_apply, sub_apply, smul_eq_mul]
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  apply mul_left_cancel₀ hπ
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  linear_combination e1x - e0x + hshx

private lemma mem_box {a b c d : ℝ} {w : ℂ} :
    w ∈ Set.Ioo a b ×ℂ Set.Ioo c d ↔ a < w.re ∧ w.re < b ∧ c < w.im ∧ w.im < d := by
  simp only [Complex.mem_reProdIm, Set.mem_Ioo, and_assoc]

/-- `B_hi` equals the left piece on `-7/8 < Re τ < -1/25, 11/10 < Im τ < 7/5`. -/
private lemma Sector.hiB_eq_bandB1 (s : Sector) {τ : ℂ}
    (hτ : τ ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 25) ×ℂ Set.Ioo (11 / 10 : ℝ) (7 / 5)) :
    s.hiP .B τ = s.bandB1 τ := by
  refine schwartz_eqOn_box (a' := -7 / 8) (b' := -1 / 8) (y₁' := 11 / 10) (y₂' := 7 / 5)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
    (fun w hw => s.schwartzHoloAt_hiB (mem_box.mp hw).2.2.1) (fun w hw => ?_)
    (fun w hw => ?_) τ hτ
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    exact s.schwartzHoloAt_bandB1 ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg (by linarith)]; linarith, by linarith, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    exact s.hiB_eq_bandB1_top h1 h2 h3 h4

/-- The left and central pieces agree where both are defined (`Re τ < 0`): no pole crosses. -/
private lemma Sector.bandB2_eq_bandB1 (s : Sector) {τ : ℂ}
    (hτ : τ ∈ Set.Ioo (-2 / 25 : ℝ) (-1 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB2 τ = s.bandB1 τ := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hτ
  simp only [Sector.bandB2, Sector.bandB1]
  rw [s.loNearP_eq_loOffP .B (by rw [abs_of_neg (by linarith)]; linarith)
    (by rw [abs_of_neg (by linarith)]; linarith) h3.le h4.le (Or.inr (by linarith))]

/-- `B_hi` equals the central piece on `|Re τ| < 2/25, 11/10 < Im τ < 7/5`. -/
private lemma Sector.hiB_eq_bandB2 (s : Sector) {τ : ℂ}
    (hτ : τ ∈ Set.Ioo (-2 / 25 : ℝ) (2 / 25) ×ℂ Set.Ioo (11 / 10 : ℝ) (7 / 5)) :
    s.hiP .B τ = s.bandB2 τ := by
  refine schwartz_eqOn_box (a' := -2 / 25) (b' := -1 / 25) (y₁' := 11 / 10) (y₂' := 7 / 5)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
    (fun w hw => s.schwartzHoloAt_hiB (mem_box.mp hw).2.2.1) (fun w hw => ?_)
    (fun w hw => ?_) τ hτ
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    exact s.schwartzHoloAt_bandB2 (abs_lt.mpr ⟨by linarith, h2⟩) (by linarith) h4
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    rw [s.hiB_eq_bandB1 (mem_box.mpr ⟨by linarith, h2, h3, h4⟩),
      s.bandB2_eq_bandB1 (mem_box.mpr ⟨h1, h2, by linarith, h4⟩)]

/-- The right piece is the left piece translated by `1`, on `1/8 < Re τ < 7/8`. -/
private lemma Sector.bandB3_eq_bandB1_sub_one (s : Sector) {τ : ℂ}
    (hτ : τ ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB3 τ = s.bandB1 (τ - 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hτ
  have hre : (τ - 1).re = τ.re - 1 := by simp
  have him : (τ - 1).im = τ.im := by simp
  have hoff : InLoOff (τ - 1) := ⟨by rw [hre, abs_of_neg (by linarith)]; linarith,
    by rw [hre, abs_of_neg (by linarith)]; linarith, by rw [him]; linarith, by rw [him]; linarith⟩
  have hoff1 : InLoOff (τ - 1 + 1) := by
    rw [sub_add_cancel]
    exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by rw [abs_of_pos (by linarith)]; linarith,
      h3.le, h4.le⟩
  have hp := s.loOffP_B_add_one hoff hoff1
  rw [sub_add_cancel] at hp
  simp only [Sector.bandB3, Sector.bandB1, hp]

/-- `B_hi` equals the right piece on `1/25 < Re τ < 7/8, 11/10 < Im τ < 7/5`. -/
private lemma Sector.hiB_eq_bandB3 (s : Sector) {τ : ℂ}
    (hτ : τ ∈ Set.Ioo (1 / 25 : ℝ) (7 / 8) ×ℂ Set.Ioo (11 / 10 : ℝ) (7 / 5)) :
    s.hiP .B τ = s.bandB3 τ := by
  refine schwartz_eqOn_box (a' := 1 / 8) (b' := 7 / 8) (y₁' := 11 / 10) (y₂' := 7 / 5)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
    (fun w hw => s.schwartzHoloAt_hiB (mem_box.mp hw).2.2.1) (fun w hw => ?_)
    (fun w hw => ?_) τ hτ
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    exact s.schwartzHoloAt_bandB3 ⟨by rw [abs_of_pos (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith, by linarith, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    have him : (w - 1).im = w.im := by simp
    have hA := s.hiP_add_one (p := .B) (by decide) (w := w - 1) (by rw [him]; linarith)
    rw [sub_add_cancel] at hA
    rw [hA, s.hiB_eq_bandB1 (mem_box.mpr ⟨by simp; linarith, by simp; linarith,
      by rw [him]; exact h3, by rw [him]; exact h4⟩),
      s.bandB3_eq_bandB1_sub_one (mem_box.mpr ⟨h1, h2, by linarith, h4⟩)]

/-- The central and right pieces agree on their overlap `1/25 < Re τ < 2/25` (both equal `B_hi`
on the top, so the identity theorem applies across the residue of `B_s` at `S • τ`). -/
private lemma Sector.bandB2_eq_bandB3 (s : Sector) {τ : ℂ}
    (hτ : τ ∈ Set.Ioo (1 / 25 : ℝ) (2 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB2 τ = s.bandB3 τ := by
  refine schwartz_eqOn_box (a' := 1 / 25) (b' := 2 / 25) (y₁' := 11 / 10) (y₂' := 7 / 5)
    le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (fun w hw => ?_)
    (fun w hw => ?_) (fun w hw => ?_) τ hτ
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    exact s.schwartzHoloAt_bandB2 (abs_lt.mpr ⟨by linarith, h2⟩) h3 h4
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    exact s.schwartzHoloAt_bandB3 ⟨by rw [abs_of_pos (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    rw [← s.hiB_eq_bandB2 (mem_box.mpr ⟨by linarith, h2, h3, h4⟩),
      ← s.hiB_eq_bandB3 (mem_box.mpr ⟨h1, by linarith, h3, h4⟩)]

/-- The `B` family on the strip `|Re τ| < 7/8, 7/10 < Im τ < 7/5`, from the three pieces. -/
private def Sector.bandB (s : Sector) (u : ℂ) : 𝓢(E8, ℂ) :=
  if u.re < -1 / 20 then s.bandB1 u else if u.re < 1 / 20 then s.bandB2 u else s.bandB3 u

private lemma Sector.bandB_eq_bandB1 (s : Sector) {u : ℂ}
    (hu : u ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB u = s.bandB1 u := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hu
  unfold Sector.bandB
  split_ifs with ha hb
  · rfl
  · exact s.bandB2_eq_bandB1 (mem_box.mpr ⟨by linarith, h2, h3, h4⟩)
  · exact absurd (by linarith) hb

private lemma Sector.bandB_eq_bandB2 (s : Sector) {u : ℂ}
    (hu : u ∈ Set.Ioo (-2 / 25 : ℝ) (2 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB u = s.bandB2 u := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hu
  unfold Sector.bandB
  split_ifs with ha hb
  · exact (s.bandB2_eq_bandB1 (mem_box.mpr ⟨h1, by linarith, h3, h4⟩)).symm
  · rfl
  · exact (s.bandB2_eq_bandB3 (mem_box.mpr ⟨by linarith, h2, h3, h4⟩)).symm

private lemma Sector.bandB_eq_bandB3 (s : Sector) {u : ℂ}
    (hu : u ∈ Set.Ioo (1 / 25 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB u = s.bandB3 u := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hu
  unfold Sector.bandB
  split_ifs with ha hb
  · exact absurd ha (by linarith)
  · exact s.bandB2_eq_bandB3 (mem_box.mpr ⟨h1, by linarith, h3, h4⟩)
  · rfl

private lemma isOpen_box (a b c d : ℝ) : IsOpen (Set.Ioo a b ×ℂ Set.Ioo c d) :=
  isOpen_Ioo.reProdIm isOpen_Ioo

private lemma Sector.schwartzHoloAt_bandB (s : Sector) {u₀ : ℂ}
    (hu₀ : u₀ ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    SchwartzHoloAt s.bandB u₀ := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hu₀
  rcases lt_or_ge u₀.re (-1 / 25) with ha | ha
  · have hm : u₀ ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
      mem_box.mpr ⟨h1, ha, h3, h4⟩
    refine (s.schwartzHoloAt_bandB1 ⟨by rw [abs_of_neg (by linarith)]; linarith,
      by rw [abs_of_neg (by linarith)]; linarith, h3, h4⟩).congr ?_
    filter_upwards [(isOpen_box _ _ _ _).mem_nhds hm] with u hu
    exact (s.bandB_eq_bandB1 hu).symm
  rcases lt_or_ge u₀.re (1 / 25) with hb | hb
  · have hm : u₀ ∈ Set.Ioo (-2 / 25 : ℝ) (2 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
      mem_box.mpr ⟨by linarith, by linarith, h3, h4⟩
    refine (s.schwartzHoloAt_bandB2 (abs_lt.mpr ⟨by linarith, by linarith⟩) h3 h4).congr ?_
    filter_upwards [(isOpen_box _ _ _ _).mem_nhds hm] with u hu
    exact (s.bandB_eq_bandB2 hu).symm
  · have hm : u₀ ∈ Set.Ioo (1 / 50 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
      mem_box.mpr ⟨by linarith, h2, h3, h4⟩
    rcases lt_or_ge u₀.re (2 / 25) with hc | hc
    · have hm2 : u₀ ∈ Set.Ioo (-2 / 25 : ℝ) (2 / 25) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
        mem_box.mpr ⟨by linarith, hc, h3, h4⟩
      refine (s.schwartzHoloAt_bandB2 (abs_lt.mpr ⟨by linarith, hc⟩) h3 h4).congr ?_
      filter_upwards [(isOpen_box _ _ _ _).mem_nhds hm2] with u hu
      exact (s.bandB_eq_bandB2 hu).symm
    · have hm3 : u₀ ∈ Set.Ioo (1 / 25 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
        mem_box.mpr ⟨by linarith, h2, h3, h4⟩
      refine (s.schwartzHoloAt_bandB3 ⟨by rw [abs_of_pos (by linarith)]; linarith,
        by rw [abs_of_pos (by linarith)]; linarith, h3, h4⟩).congr ?_
      filter_upwards [(isOpen_box _ _ _ _).mem_nhds hm3] with u hu
      exact (s.bandB_eq_bandB3 hu).symm

/-- `bandB` is `1`-periodic where both points lie in the strip. -/
private lemma Sector.bandB_add_one (s : Sector) {u : ℂ}
    (hu : u ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5))
    (hu1 : u + 1 ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.bandB (u + 1) = s.bandB u := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hu
  obtain ⟨g1, g2, -, -⟩ := mem_box.mp hu1
  simp only [Complex.add_re, Complex.one_re] at g1 g2
  rw [s.bandB_eq_bandB3 (mem_box.mpr ⟨by simp; linarith, by simp; linarith, by simpa using h3,
      by simpa using h4⟩),
    s.bandB3_eq_bandB1_sub_one (mem_box.mpr ⟨by simp; linarith, by simp; linarith,
      by simpa using h3, by simpa using h4⟩), add_sub_cancel_right,
    s.bandB_eq_bandB1 (mem_box.mpr ⟨h1, by linarith, h3, h4⟩)]

/-- `bandB` agrees with `B_hi` on the top of the strip. -/
private lemma Sector.hiB_eq_bandB (s : Sector) {u : ℂ}
    (hu : u ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (11 / 10 : ℝ) (7 / 5)) :
    s.hiP .B u = s.bandB u := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hu
  rcases lt_or_ge u.re (-1 / 25) with ha | ha
  · rw [s.bandB_eq_bandB1 (mem_box.mpr ⟨h1, ha, by linarith, h4⟩)]
    exact s.hiB_eq_bandB1 (mem_box.mpr ⟨h1, ha, h3, h4⟩)
  rcases lt_or_ge u.re (2 / 25) with hb | hb
  · rw [s.bandB_eq_bandB2 (mem_box.mpr ⟨by linarith, hb, by linarith, h4⟩)]
    exact s.hiB_eq_bandB2 (mem_box.mpr ⟨by linarith, hb, h3, h4⟩)
  · rw [s.bandB_eq_bandB3 (mem_box.mpr ⟨by linarith, h2, by linarith, h4⟩)]
    exact s.hiB_eq_bandB3 (mem_box.mpr ⟨by linarith, h2, h3, h4⟩)

/-- The integer shift bringing `Re τ` into `[-1/2, 1/2)`. -/
private def reShift (τ : ℂ) : ℤ := ⌊τ.re + 1 / 2⌋

private lemma reShift_bounds (τ : ℂ) :
    -1 / 2 ≤ (τ - reShift τ).re ∧ (τ - reShift τ).re < 1 / 2 := by
  have h1 := Int.floor_le (τ.re + 1 / 2)
  have h2 := Int.lt_floor_add_one (τ.re + 1 / 2)
  simp only [reShift, Complex.sub_re, Complex.intCast_re]
  constructor <;> linarith

private lemma reShift_add_one (τ : ℂ) : reShift (τ + 1) = reShift τ + 1 := by
  simp only [reShift, Complex.add_re, Complex.one_re]
  rw [show τ.re + 1 + 1 / 2 = (τ.re + 1 / 2) + 1 by ring, Int.floor_add_one]

/-- **The global `B` family** on `{Im τ > 7/10}`: `B_hi` above `11/10`, and the `1`-periodic
extension of `bandB` below. -/
private def Sector.globB (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if 11 / 10 < τ.im then s.hiP .B τ else s.bandB (τ - reShift τ)

private lemma Sector.globB_add_one (s : Sector) (τ : ℂ) :
    s.globB (τ + 1) = s.globB τ := by
  unfold Sector.globB
  have him1 : (τ + 1).im = τ.im := by simp
  rw [him1]
  split_ifs with h
  · exact s.hiP_add_one (p := .B) (by decide) h.le
  · rw [reShift_add_one]; push_cast; ring_nf

private lemma Sector.globB_eq_hiB (s : Sector) {τ : ℂ} (him : 11 / 10 < τ.im) :
    s.globB τ = s.hiP .B τ := by
  unfold Sector.globB; rw [ite_eq_left him]

/-- On `Im τ < 7/5`, `globB` is `bandB` after any integer shift that lands in the strip. -/
private lemma Sector.globB_eq_bandB_sub (s : Sector) {τ : ℂ} (him₁ : 7 / 10 < τ.im)
    (him₂ : τ.im < 7 / 5) (m : ℤ) (hm : |(τ - m).re| < 3 / 4) :
    s.globB τ = s.bandB (τ - m) := by
  have hre := abs_lt.mp hm
  have hsub_im : (τ - m).im = τ.im := by simp
  have hstrip : τ - m ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
    mem_box.mpr ⟨by linarith, by linarith, by rw [hsub_im]; exact him₁,
      by rw [hsub_im]; exact him₂⟩
  unfold Sector.globB
  split_ifs with h
  · have hp := s.hiP_add_int (p := .B) (by decide) (w := τ - m) (by rw [hsub_im]; exact h.le) m
    rw [sub_add_cancel] at hp
    rw [hp]
    exact s.hiB_eq_bandB (mem_box.mpr ⟨by linarith, by linarith, by rw [hsub_im]; exact h,
      by rw [hsub_im]; exact him₂⟩)
  · obtain ⟨hb1, hb2⟩ := reShift_bounds τ
    have hk : ((reShift τ : ℤ) : ℝ) - m < 2 ∧ (-2 : ℝ) < ((reShift τ : ℤ) : ℝ) - m := by
      simp only [Complex.sub_re, Complex.intCast_re] at hb1 hb2 hre
      constructor <;> linarith
    have hk' : reShift τ - m < 2 ∧ -2 < reShift τ - m :=
      ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hsub_im' : (τ - reShift τ).im = τ.im := by simp
    have hs : τ - reShift τ ∈ Set.Ioo (-7 / 8 : ℝ) (7 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) :=
      mem_box.mpr ⟨by linarith, by linarith, by rw [hsub_im']; exact him₁,
        by rw [hsub_im']; exact him₂⟩
    have hcases : reShift τ = m ∨ reShift τ = m + 1 ∨ reShift τ + 1 = m := by omega
    rcases hcases with e | e | e
    · rw [e]
    · -- `τ - m = (τ - reShift τ) + 1`
      have e' : τ - (m : ℂ) = (τ - reShift τ) + 1 := by rw [e]; push_cast; ring
      rw [e', s.bandB_add_one hs (by rw [← e']; exact hstrip)]
    · have e' : τ - (reShift τ : ℂ) = (τ - m) + 1 := by rw [← e]; push_cast; ring
      rw [e', s.bandB_add_one hstrip (by rw [← e']; exact hs)]

/-- `globB` is holomorphic on `{Im τ > 7/10}`. -/
private lemma Sector.schwartzHoloAt_globB (s : Sector) {w₀ : ℂ} (him : 7 / 10 < w₀.im) :
    SchwartzHoloAt s.globB w₀ := by
  rcases lt_or_ge (11 / 10) w₀.im with h | h
  · refine (s.schwartzHoloAt_hiB h).congr ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact (s.globB_eq_hiB hw).symm
  · set m := reShift w₀
    obtain ⟨hb1, hb2⟩ := reShift_bounds w₀
    have hsub_im : (w₀ - m).im = w₀.im := by simp
    have hbandB : SchwartzHoloAt (fun w => s.bandB (w - m)) w₀ := by
      intro q x v
      exact (s.schwartzHoloAt_bandB (mem_box.mpr ⟨by linarith, by linarith,
        by rw [hsub_im]; exact him, by rw [hsub_im]; linarith⟩) q x v).comp w₀
          (differentiableAt_id.sub_const _)
    refine hbandB.congr ?_
    let U : Set ℂ := {w | |(w - m).re| < 3 / 4 ∧ 7 / 10 < w.im ∧ w.im < 7 / 5}
    have hU : IsOpen U :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp
        (continuous_id.sub continuous_const))) continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hw₀ : w₀ ∈ U := ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, him, by linarith⟩
    filter_upwards [hU.mem_nhds hw₀] with w hw
    exact (s.globB_eq_bandB_sub hw.2.1 hw.2.2 m hw.1).symm

private lemma Sector.globB_add_int (s : Sector) (τ : ℂ) (n : ℤ) :
    s.globB (τ + n) = s.globB τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have e : τ + (((k : ℤ) + 1 : ℤ) : ℂ) = (τ + ((k : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [e, s.globB_add_one, ih]
  | pred k ih =>
    have e : τ + ((-(k : ℤ) : ℤ) : ℂ) = (τ + ((-(k : ℤ) - 1 : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [← ih, e, s.globB_add_one]

private lemma Sector.hiF_add_one (s : Sector) {τ : ℂ} (him : 11 / 10 ≤ τ.im) :
    s.hiF (τ + 1) = s.hiF τ + (π * I) • s.hiP .B τ := by
  ext x
  simp only [Sector.hiF, add_apply, smul_apply, smul_eq_mul,
    s.hiP_add_one (p := .A) (by decide) him, s.hiP_add_one (p := .B) (by decide) him]
  ring

private lemma Sector.hiF_add_int (s : Sector) {τ : ℂ} (him : 11 / 10 ≤ τ.im) (n : ℤ) :
    s.hiF (τ + n) = s.hiF τ + (π * I * n) • s.hiP .B τ := by
  ext x
  simp only [Sector.hiF, add_apply, smul_apply, smul_eq_mul,
    s.hiP_add_int (p := .A) (by decide) him, s.hiP_add_int (p := .B) (by decide) him]
  ring

/-- The shift law of the `lo` family `F_lo = T_{3/2}(Φ_s) + e(τ)` on the left half of the strip,
by the identity theorem from the top, where it is the shift law of `F_hi`. -/
private lemma Sector.loFG_add_one (s : Sector) {u : ℂ}
    (hu : u ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5)) :
    s.loFG (u + 1) = s.loFG u + (π * I) • s.globB u := by
  have hholo : ∀ w ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5),
      SchwartzHoloAt s.loFG w ∧ SchwartzHoloAt s.loFG (w + 1) := by
    intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
    refine ⟨fun q x v => s.differentiableAt_loFG (abs_lt.mpr ⟨by linarith, by linarith⟩) h3 h4
      q x v, fun q x v => s.differentiableAt_loFG ?_ (by simpa using h3) (by simpa using h4) q x v⟩
    rw [Complex.add_re, Complex.one_re, abs_lt]; constructor <;> linarith
  refine schwartz_eqOn_box (a' := -7 / 8) (b' := -1 / 8) (y₁' := 11 / 10) (y₂' := 7 / 5)
    le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    (F := fun w => s.loFG (w + 1)) (G := fun w => s.loFG w + (π * I) • s.globB w)
    (fun w hw q x v => ((hholo w hw).2 q x v).comp w (differentiableAt_id.add_const _))
    (fun w hw => by
      have hB := s.schwartzHoloAt_globB (by linarith [(mem_box.mp hw).2.2.1] : 7 / 10 < w.im)
      intro q x v
      simp only [iteratedFDeriv_schwartz_add, iteratedFDeriv_schwartz_smul]
      exact ((hholo w hw).1 q x v).add ((hB q x v).const_mul _))
    (fun w hw => ?_) u hu
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
  have h1' : (w + 1).im = w.im := by simp
  rw [← s.hiF_eq_loFG (by rw [Complex.add_re, Complex.one_re, abs_lt]; constructor <;> linarith)
      (by rw [h1']; exact h3) (by rw [h1']; exact h4),
    ← s.hiF_eq_loFG (abs_lt.mpr ⟨by linarith, by linarith⟩) h3 h4, s.hiF_add_one h3.le,
    s.globB_eq_hiB h3]

/-- **The global `F` family** on `{Im τ > 7/10}`: `F_hi` above `11/10`, and below
`F(τ) = F_lo(τ - n) + πi n B(τ)` with `n` the shift of `Re τ` into `[-1/2, 1/2)`. -/
private def Sector.globF (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if 11 / 10 < τ.im then s.hiF τ
  else s.loFG (τ - reShift τ) + (π * I * reShift τ) • s.globB τ

private lemma Sector.globF_eq_hiF (s : Sector) {τ : ℂ} (him : 11 / 10 < τ.im) :
    s.globF τ = s.hiF τ := by
  unfold Sector.globF; rw [ite_eq_left him]

/-- On `Im τ < 7/5`, `globF τ = F_lo(τ - m) + πi m B(τ)` for any integer shift into the strip. -/
private lemma Sector.globF_eq_loFG_sub (s : Sector) {τ : ℂ} (him₁ : 7 / 10 < τ.im)
    (him₂ : τ.im < 7 / 5) (m : ℤ) (hm : |(τ - m).re| < 3 / 4) :
    s.globF τ = s.loFG (τ - m) + (π * I * m) • s.globB τ := by
  have hre := abs_lt.mp hm
  have hsub_im : (τ - m).im = τ.im := by simp
  unfold Sector.globF
  split_ifs with h
  · have hp := s.hiF_add_int (τ := τ - m) (by rw [hsub_im]; exact h.le) m
    rw [sub_add_cancel] at hp
    have hB := s.hiP_add_int (p := .B) (by decide) (w := τ - m) (by rw [hsub_im]; exact h.le) m
    rw [sub_add_cancel] at hB
    rw [hp, s.hiF_eq_loFG (abs_lt.mpr ⟨by linarith, by linarith⟩) (by rw [hsub_im]; exact h)
      (by rw [hsub_im]; exact him₂), ← hB, s.globB_eq_hiB h]
  · obtain ⟨hb1, hb2⟩ := reShift_bounds τ
    have hk : ((reShift τ : ℤ) : ℝ) - m < 2 ∧ (-2 : ℝ) < ((reShift τ : ℤ) : ℝ) - m := by
      simp only [Complex.sub_re, Complex.intCast_re] at hb1 hb2 hre
      constructor <;> linarith
    have hk' : reShift τ - m < 2 ∧ -2 < reShift τ - m :=
      ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
    have hcases : reShift τ = m ∨ reShift τ = m + 1 ∨ reShift τ + 1 = m := by omega
    have hsub_im' : (τ - reShift τ).im = τ.im := by simp
    rcases hcases with e | e | e
    · rw [e]
    · -- `τ - m = (τ - reShift τ) + 1`, with `τ - reShift τ` on the left half of the strip
      have e' : τ - (m : ℂ) = (τ - reShift τ) + 1 := by rw [e]; push_cast; ring
      have hl : τ - reShift τ ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) := by
        refine mem_box.mpr ⟨by linarith, ?_, by rw [hsub_im']; exact him₁,
          by rw [hsub_im']; exact him₂⟩
        have : (τ - (m : ℂ)).re = (τ - reShift τ).re + 1 := by rw [e']; simp
        linarith
      have hg := s.globB_add_int (τ - reShift τ) (reShift τ)
      rw [sub_add_cancel] at hg
      rw [e', s.loFG_add_one hl, hg, e]
      ext x
      simp only [add_apply, smul_apply, smul_eq_mul]
      push_cast; ring
    · have e' : τ - (reShift τ : ℂ) = (τ - m) + 1 := by rw [← e]; push_cast; ring
      have hl : τ - (m : ℂ) ∈ Set.Ioo (-7 / 8 : ℝ) (-1 / 8) ×ℂ Set.Ioo (7 / 10 : ℝ) (7 / 5) := by
        refine mem_box.mpr ⟨by linarith, ?_, by rw [hsub_im]; exact him₁,
          by rw [hsub_im]; exact him₂⟩
        have : (τ - (reShift τ : ℂ)).re = (τ - m).re + 1 := by rw [e']; simp
        linarith
      have hg := s.globB_add_int (τ - m) m
      rw [sub_add_cancel] at hg
      rw [e', s.loFG_add_one hl, hg, ← e]
      ext x
      simp only [add_apply, smul_apply, smul_eq_mul]
      push_cast; ring

/-- `globF` is holomorphic on `{Im τ > 7/10}`. -/
private lemma Sector.schwartzHoloAt_globF (s : Sector) {w₀ : ℂ} (him : 7 / 10 < w₀.im) :
    SchwartzHoloAt s.globF w₀ := by
  rcases lt_or_ge (11 / 10) w₀.im with h | h
  · refine SchwartzHoloAt.congr (F := s.hiF) (fun q x v => s.differentiableAt_hiF h q x v) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact (s.globF_eq_hiF hw).symm
  · set m := reShift w₀
    obtain ⟨hb1, hb2⟩ := reShift_bounds w₀
    have hsub_im : (w₀ - m).im = w₀.im := by simp
    have hB := s.schwartzHoloAt_globB him
    have hL : ∀ q x v, DifferentiableAt ℂ
        (fun w => iteratedFDeriv ℝ q (s.loFG w) x v) (w₀ - m) := fun q x v =>
      s.differentiableAt_loFG (abs_lt.mpr ⟨by linarith, by linarith⟩)
        (by rw [hsub_im]; exact him) (by rw [hsub_im]; linarith) q x v
    have hG : SchwartzHoloAt (fun w => s.loFG (w - m) + (π * I * m) • s.globB w) w₀ := by
      intro q x v
      simp only [iteratedFDeriv_schwartz_add, iteratedFDeriv_schwartz_smul]
      exact ((hL q x v).comp w₀ (differentiableAt_id.sub_const _)).add
        ((hB q x v).const_mul _)
    refine hG.congr ?_
    let U : Set ℂ := {w | |(w - m).re| < 3 / 4 ∧ 7 / 10 < w.im ∧ w.im < 7 / 5}
    have hU : IsOpen U :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp
        (continuous_id.sub continuous_const))) continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const))
    have hw₀ : w₀ ∈ U := ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, him, by linarith⟩
    filter_upwards [hU.mem_nhds hw₀] with w hw
    exact (s.globF_eq_loFG_sub hw.2.1 hw.2.2 m hw.1).symm

/-- The shift law `F(τ + 1) = F(τ) + πi B(τ)` on `{Im τ > 7/10}`. -/
private lemma Sector.globF_add_one (s : Sector) (τ : ℂ) :
    s.globF (τ + 1) = s.globF τ + (π * I) • s.globB τ := by
  have him1 : (τ + 1).im = τ.im := by simp
  unfold Sector.globF
  rw [him1]
  split_ifs with h
  · rw [s.hiF_add_one h.le, s.globB_eq_hiB h]
  · rw [reShift_add_one, s.globB_add_one]
    have e : τ + 1 - ((reShift τ + 1 : ℤ) : ℂ) = τ - reShift τ := by push_cast; ring
    rw [e]
    ext x
    simp only [add_apply, smul_apply, smul_eq_mul]
    push_cast; ring

end BandFamily

/-! ### Section 4G: the sample identities `F(τ)(√(2m)) = e^{2πimτ}`

For `Im τ > 11/10` and `m ≥ 1`, `F_s(τ)` takes the value `e^{2πimτ}` at radius `√(2m)` and has
radial derivative `2πiτ√(2m) e^{2πimτ}` there (`Sector.globF_sample_eval`,
`Sector.globF_sample_deriv`). On the junction box `T_1 = T_{3/2} + e^{πiτr²}`; above `τ` there is
no pole, so `T_{3/2} = T_Y` for every `Y > 3/2`. At `r² = 2m` the ray factor
`e^{-πir²} + e^{πir²} - 2` vanishes to second order, and the horizontal and upper pieces are
`O((2+Y)³ e^{-πY})` together with their Lipschitz constants in `r²` (polynomial growth of
`g3_s(τ, ·)` high up, exponential decay of `Φ_s` on the axis). So `T_{3/2}` and its
`r²`-derivative vanish at `2m`; the identity theorem extends both identities to `Im τ > 11/10`. -/

/-! #### Polynomial bounds for `g3(τ, ·)` high up -/

section SampleBounds

/-- `‖H₄(τ, w)‖` is bounded once `‖j(τ) - j(w)‖ ≥ c e^{2π Im w}`. -/
private lemma norm_H4_le_of_denom {τ w : ℍ} {c : ℝ} (hc : 0 < c) (hτ : 1 / 2 ≤ τ.im)
    (hw : 1 / 2 ≤ w.im) (hD : c * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖) :
    ‖H4 τ w‖ ≤ 400 * 400 * 800 * (2 : ℝ) ^ 40 / c := by
  obtain ⟨-, b4τ, -⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  obtain ⟨-, b4w, b6w⟩ := norm_E2_E₄_E₆_le_of_half_le hw
  obtain ⟨hΔ, -⟩ := norm_discriminant_bounds_of_half_le hw
  have he : 0 < Real.exp (2 * π * w.im) := Real.exp_pos _
  have he' : Real.exp (-2 * π * w.im) = (Real.exp (2 * π * w.im))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  unfold H4
  rw [norm_div, norm_div, norm_mul, norm_mul]
  have hΔpos : 0 < 1 / (2 : ℝ) ^ 40 * Real.exp (-2 * π * w.im) := by positivity
  calc ‖E₄ τ‖ * ‖E₄ w‖ * ‖E₆ w‖ / ‖ModularForm.discriminant w‖ / ‖jInv τ - jInv w‖
      ≤ 400 * 400 * 800 / (1 / (2 : ℝ) ^ 40 * Real.exp (-2 * π * w.im)) /
          (c * Real.exp (2 * π * w.im)) := by gcongr
    _ = 400 * 400 * 800 * (2 : ℝ) ^ 40 / c := by
        rw [he']; field_simp

/-- `‖H₆(τ, w)‖` is bounded once `‖j(τ) - j(w)‖ ≥ c e^{2π Im w}`. -/
private lemma norm_H6_le_of_denom {τ w : ℍ} {c : ℝ} (hc : 0 < c) (hτ : 1 / 2 ≤ τ.im)
    (hw : 1 / 2 ≤ w.im) (hD : c * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖) :
    ‖H6 τ w‖ ≤ 800 * 400 ^ 2 * (2 : ℝ) ^ 40 / c := by
  obtain ⟨-, -, b6τ⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  obtain ⟨-, b4w, -⟩ := norm_E2_E₄_E₆_le_of_half_le hw
  obtain ⟨hΔ, -⟩ := norm_discriminant_bounds_of_half_le hw
  have he : 0 < Real.exp (2 * π * w.im) := Real.exp_pos _
  have he' : Real.exp (-2 * π * w.im) = (Real.exp (2 * π * w.im))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  unfold H6
  rw [norm_div, norm_div, norm_mul, norm_pow]
  have hΔpos : 0 < 1 / (2 : ℝ) ^ 40 * Real.exp (-2 * π * w.im) := by positivity
  calc ‖E₆ τ‖ * ‖E₄ w‖ ^ 2 / ‖ModularForm.discriminant w‖ / ‖jInv τ - jInv w‖
      ≤ 800 * 400 ^ 2 / (1 / (2 : ℝ) ^ 40 * Real.exp (-2 * π * w.im)) /
          (c * Real.exp (2 * π * w.im)) := by gcongr
    _ = 800 * 400 ^ 2 * (2 : ℝ) ^ 40 / c := by
        rw [he']; field_simp

/-- Linear growth of the logarithm-type primitive `L`. -/
private lemma norm_L_le {w : ℍ} (hw : 1 / 2 ≤ w.im) :
    ‖L w‖ ≤ Real.log 2 + 16 * π * |w.re| + 16 * π * |w.im - 1| := by
  have hθ : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖(π : ℂ) * I * theta4 z ^ 4‖ ≤ 16 * π := by
    intro z hz
    obtain ⟨-, h2⟩ := norm_theta4_bounds_of_half_le hz
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow]
    have : ‖theta4 z‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    nlinarith [Real.pi_pos]
  have h1 : ‖∫ x : ℝ in (0 : ℝ)..w.re, π * I * theta4 (ofComplex (x + I)) ^ 4‖ ≤
      16 * π * |w.re - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    have hx : ofComplex ((x : ℂ) + I) = ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) := by simp
    rw [hx, ofComplex_line one_pos]
    exact hθ _ (by simp; norm_num)
  have h2 : ‖∫ y : ℝ in (1 : ℝ)..w.im, π * I * theta4 (ofComplex (w.re + y * I)) ^ 4‖ ≤
      16 * π * |w.im - 1| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy' : 1 / 2 ≤ y := by
      rcases Set.mem_uIoc.mp hy with h | h <;> linarith [h.1]
    rw [ofComplex_line (by linarith)]
    exact hθ _ (by simpa using hy')
  unfold L
  refine (norm_add_le (-(Real.log 2 : ℂ)) _).trans ?_
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
  have h3 := norm_add_le (∫ x : ℝ in (0 : ℝ)..w.re, π * I * theta4 (ofComplex (x + I)) ^ 4)
    (I * ∫ y : ℝ in (1 : ℝ)..w.im, π * I * theta4 (ofComplex (w.re + y * I)) ^ 4)
  rw [norm_mul, Complex.norm_I, one_mul] at h3
  rw [sub_zero] at h1
  linarith

end SampleBounds

section SampleBounds2

private lemma K2_ne_zero' (t : ℍ) : K2 t ≠ 0 := by
  unfold K2
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (theta3_ne_zero t)))
    (pow_ne_zero _ (theta4_ne_zero t))) (pow_ne_zero _ (theta2_ne_zero t))

private lemma exists_exp_ge (A k : ℝ) (hk : 0 < k) :
    ∃ Y₀ : ℝ, 1 / 2 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → A ≤ Real.exp (k * y) := by
  refine ⟨max (1 / 2) (Real.log (|A| + 1) / k), le_max_left _ _, fun y hy => ?_⟩
  have h1 : Real.log (|A| + 1) ≤ k * y := by
    have := (le_max_right _ _).trans hy
    rw [div_le_iff₀ hk] at this; linarith
  calc A ≤ |A| + 1 := by linarith [le_abs_self A]
    _ = Real.exp (Real.log (|A| + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (k * y) := Real.exp_le_exp.mpr h1

private lemma norm_psi0_le {w : ℍ} (hw : 1 / 2 ≤ w.im) :
    ‖psi0 w‖ ≤ 4096 * Real.exp (2 * π * w.im) := by
  obtain ⟨-, h3⟩ := norm_theta3_bounds_of_half_le hw
  obtain ⟨-, h4⟩ := norm_theta4_bounds_of_half_le hw
  obtain ⟨h2, -⟩ := norm_theta2_bounds_of_half_le hw
  have he8 : Real.exp (-π * w.im / 4) ^ 8 = (Real.exp (2 * π * w.im))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have hnum : ‖theta3 w ^ 4 + theta4 w ^ 4‖ ≤ 32 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    have a : ‖theta3 w‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    have b : ‖theta4 w‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    linarith
  have hden : (Real.exp (2 * π * w.im))⁻¹ ≤ ‖theta2 w‖ ^ 8 := by
    rw [← he8]; gcongr
  unfold psi0
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
  calc 128 * ‖theta3 w ^ 4 + theta4 w ^ 4‖ / ‖theta2 w‖ ^ 8
      ≤ 128 * 32 / (Real.exp (2 * π * w.im))⁻¹ := by gcongr
    _ = 4096 * Real.exp (2 * π * w.im) := by rw [div_inv_eq_mul]; norm_num

/-- `M₀(t, w)` stays bounded as `Im w → ∞`. -/
private lemma exists_M0_high_bound (t : ℍ) :
    ∃ K Y₀ : ℝ, 0 ≤ K ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im → ‖M0 t w‖ ≤ K := by
  obtain ⟨Y₀, hY₀, hexp⟩ := exists_exp_ge ((2 : ℝ) ^ 25 * ‖K2 t‖) (2 * π) (by positivity)
  set A : ℝ := ‖theta3 t ^ 4 * theta4 t ^ 4‖
  refine ⟨A * 4096 * (2 : ℝ) ^ 25, Y₀, by positivity, hY₀, fun w hw => ?_⟩
  have hw' : 1 / 2 ≤ w.im := hY₀.trans hw
  have he := hexp w.im hw
  have hepos : 0 < Real.exp (2 * π * w.im) := Real.exp_pos _
  obtain ⟨hK2w, -⟩ := norm_K2_bounds_of_half_le hw'
  have hden : 1 / (2 : ℝ) ^ 25 * Real.exp (2 * π * w.im) ≤ ‖K2 t - K2 w‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le (K2 w) (K2 t)
    have h2 : ‖K2 t‖ ≤ 1 / (2 : ℝ) ^ 25 * Real.exp (2 * π * w.im) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
    linarith
  unfold M0
  rw [norm_div, norm_mul]
  calc A * ‖psi0 w‖ / ‖K2 t - K2 w‖
      ≤ A * (4096 * Real.exp (2 * π * w.im)) /
          (1 / (2 : ℝ) ^ 25 * Real.exp (2 * π * w.im)) := by
        gcongr
        exact norm_psi0_le hw'
    _ = A * 4096 * (2 : ℝ) ^ 25 := by field_simp

/-- `Q₀(t, w)` stays bounded as `Im w → ∞`. -/
private lemma exists_Q0_high_bound (t : ℍ) :
    ∃ K Y₀ : ℝ, 0 ≤ K ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im → ‖Q0 t w‖ ≤ K := by
  have hK2 : 0 < ‖K2 t‖ := norm_pos_iff.mpr (K2_ne_zero' t)
  obtain ⟨Y₀, hY₀, hexp⟩ := exists_exp_ge ((2 : ℝ) ^ 37 / ‖K2 t‖) π Real.pi_pos
  set A : ℝ := ‖theta3 t ^ 4 * theta4 t ^ 4‖
  refine ⟨128 * A * (97 * 4 ^ 8) / (‖K2 t‖ / 2), Y₀, by positivity, hY₀, fun w hw => ?_⟩
  have hw' : 1 / 2 ≤ w.im := hY₀.trans hw
  have he := hexp w.im hw
  have hepos : 0 < Real.exp (π * w.im) := Real.exp_pos _
  obtain ⟨-, hKS, -, -⟩ := norm_K2_S_bounds_of_half_le hw'
  have hKS' : ‖K2 (ModularGroup.S • w)‖ ≤ ‖K2 t‖ / 2 := by
    have hneg : Real.exp (-π * w.im) = (Real.exp (π * w.im))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hneg] at hKS
    refine hKS.trans ?_
    rw [div_le_iff₀ hK2] at he
    rw [← div_eq_mul_inv, div_le_div_iff₀ hepos (by norm_num)]
    linarith
  have hden : ‖K2 t‖ / 2 ≤ ‖K2 t - K2 (ModularGroup.S • w)‖ := by
    have := norm_sub_norm_le (K2 t) (K2 (ModularGroup.S • w))
    linarith
  obtain ⟨-, h3⟩ := norm_theta3_bounds_of_half_le hw'
  obtain ⟨h4, -⟩ := norm_theta4_bounds_of_half_le hw'
  obtain ⟨-, h2⟩ := norm_theta2_pow_four_bounds_of_half_le hw'
  have hnum : ‖theta3 w ^ 4 + theta2 w ^ 4‖ ≤ 97 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    have a : ‖theta3 w‖ ^ 4 ≤ 2 ^ 4 := by gcongr
    have b : Real.exp (-π * w.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    nlinarith
  have hfrac : ‖(theta3 w ^ 4 + theta2 w ^ 4) / theta4 w ^ 8‖ ≤ 97 * 4 ^ 8 := by
    rw [norm_div, norm_pow]
    calc ‖theta3 w ^ 4 + theta2 w ^ 4‖ / ‖theta4 w‖ ^ 8 ≤ 97 / (1 / 4) ^ 8 := by gcongr
      _ = 97 * 4 ^ 8 := by norm_num
  rw [Q0_eq]
  have hA : ‖-128 * theta3 t ^ 4 * theta4 t ^ 4‖ = 128 * A := by
    simp only [A, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]; ring
  rw [norm_div, norm_mul, hA]
  gcongr

end SampleBounds2

section SampleBounds3

private lemma exists_g3Plus_high_bound (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) (hre : |τ.re| ≤ 1) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im →
      ‖g3Plus τ w‖ ≤ C * (1 + ‖(w : ℂ)‖) ^ 2 := by
  obtain ⟨M₀, c, hM₀, hc, hD⟩ := exists_denom_bounds_high_z
  obtain ⟨CK, hCK, hK⟩ := kernel_bounds_of_denom_bounds zero_le_one hc
  set K4 : ℝ := 400 * 400 * 800 * (2 : ℝ) ^ 40 / c
  set K6 : ℝ := 800 * 400 ^ 2 * (2 : ℝ) ^ 40 / c
  set KP : ℝ := 2 * K4 + (2 * π / 3) * ‖(τ : ℂ)‖ * (40 * K4 + 40 * K6)
  refine ⟨CK + KP + 2 * ‖(τ : ℂ)‖ * K6, τ.im + M₀, by positivity, by linarith, fun w hw => ?_⟩
  have hw' : 1 / 2 ≤ w.im := by linarith
  have hDw := hD τ w hτ hw
  have hj : c * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖ := by
    have := hDw.1; nlinarith [Real.exp_pos (2 * π * τ.im)]
  have h4 := norm_H4_le_of_denom hc hτ hw' hj
  have h6 := norm_H6_le_of_denom hc hτ hw' hj
  have hΦ : ‖PhiPlus τ w‖ ≤ CK := by
    have := (hK τ w hτ hw' hre hDw).2.2.1
    refine this.trans ?_
    have : Real.exp (-π * w.im) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    nlinarith
  obtain ⟨b2τ, -, -⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  obtain ⟨b2w, -, -⟩ := norm_E2_E₄_E₆_le_of_half_le hw'
  have hP : ‖2 * H4 τ w + (2 * I * π / 3) * (τ : ℂ) * (E2 τ * H4 τ w - E2 w * H6 τ w)‖ ≤ KP := by
    refine (norm_add_le _ _).trans ?_
    have hc1 : ‖(2 * I * π / 3 : ℂ)‖ = 2 * π / 3 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, Complex.norm_ofNat]; ring
    rw [norm_mul, norm_mul, norm_mul, hc1, Complex.norm_ofNat]
    have hs : ‖E2 τ * H4 τ w - E2 w * H6 τ w‖ ≤ 40 * K4 + 40 * K6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    have : 0 ≤ 2 * π / 3 * ‖(τ : ℂ)‖ := by positivity
    simp only [KP]
    gcongr
  set a := ‖(w : ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  rw [g3Plus_eq_quad]
  have h1 := norm_sub_le ((w : ℂ) ^ 2 * PhiPlus τ w +
      (w : ℂ) * (2 * H4 τ w + (2 * I * π / 3) * (τ : ℂ) * (E2 τ * H4 τ w - E2 w * H6 τ w)))
    (2 * (τ : ℂ) * H6 τ w)
  have h2 := norm_add_le ((w : ℂ) ^ 2 * PhiPlus τ w)
      ((w : ℂ) * (2 * H4 τ w + (2 * I * π / 3) * (τ : ℂ) * (E2 τ * H4 τ w - E2 w * H6 τ w)))
  rw [norm_mul, norm_mul, norm_pow] at h2
  rw [norm_mul, norm_mul, Complex.norm_ofNat] at h1
  have e1 : a ^ 2 * ‖PhiPlus τ w‖ ≤ a ^ 2 * CK := by gcongr
  have e2 : a * ‖2 * H4 τ w + (2 * I * π / 3) * (τ : ℂ) * (E2 τ * H4 τ w - E2 w * H6 τ w)‖ ≤
      a * KP := by gcongr
  have e3 : 2 * ‖(τ : ℂ)‖ * ‖H6 τ w‖ ≤ 2 * ‖(τ : ℂ)‖ * K6 := by gcongr
  have hKP : 0 ≤ KP := by positivity
  have hK6 : 0 ≤ 2 * ‖(τ : ℂ)‖ * K6 := by positivity
  nlinarith [sq_nonneg a, mul_nonneg ha hKP, mul_nonneg ha hCK.le, mul_nonneg ha hK6]

end SampleBounds3

section SampleBounds4

private lemma norm_L_le_lin {w : ℍ} (hw : 1 / 2 ≤ w.im) :
    ‖L w‖ ≤ (Real.log 2 + 32 * π) * (1 + ‖(w : ℂ)‖) := by
  have h := norm_L_le hw
  have hre : |w.re| ≤ ‖(w : ℂ)‖ := Complex.abs_re_le_norm _
  have him : |w.im| ≤ ‖(w : ℂ)‖ := Complex.abs_im_le_norm _
  have him1 : |w.im - 1| ≤ ‖(w : ℂ)‖ + 1 := by
    refine (abs_sub _ _).trans ?_; simp; linarith
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ha := norm_nonneg (w : ℂ)
  nlinarith [Real.pi_pos]

private lemma exists_g3Minus_high_bound (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im →
      ‖g3Minus τ w‖ ≤ C * (1 + ‖(w : ℂ)‖) ^ 2 := by
  obtain ⟨M₀, c, hM₀, hc, hD⟩ := exists_denom_bounds_high_z
  obtain ⟨KM, YM, hKM, hYM, hM⟩ := exists_M0_high_bound τ
  obtain ⟨KQ, YQ, hKQ, hYQ, hQ⟩ := exists_Q0_high_bound τ
  obtain ⟨KM', YM', hKM', hYM', hM'⟩ := exists_M0_high_bound (ModularGroup.S • τ)
  obtain ⟨KQ', YQ', hKQ', hYQ', hQ'⟩ := exists_Q0_high_bound (ModularGroup.S • τ)
  set K4 : ℝ := 400 * 400 * 800 * (2 : ℝ) ^ 40 / c
  set KL : ℝ := Real.log 2 + 32 * π
  set B : ℝ := KL * K4 + ‖L τ‖ * (KM + KQ) + ‖L_S τ‖ * ‖((τ : ℂ) ^ 4)⁻¹‖ * (KM' + KQ')
  have hKL : 0 ≤ KL := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity
  refine ⟨2 / π * B, max (max (τ.im + M₀) (max YM YQ)) (max YM' YQ'), by positivity,
    le_max_of_le_right (le_max_of_le_left hYM'), fun w hw => ?_⟩
  have hwD : τ.im + M₀ ≤ w.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
  have hwM : YM ≤ w.im :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hw
  have hwQ : YQ ≤ w.im :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hw
  have hwM' : YM' ≤ w.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hwQ' : YQ' ≤ w.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
  have hw' : 1 / 2 ≤ w.im := by linarith
  have hj : c * Real.exp (2 * π * w.im) ≤ ‖jInv τ - jInv w‖ := by
    have := (hD τ w hτ hwD).1; nlinarith [Real.exp_pos (2 * π * τ.im)]
  have h4 := norm_H4_le_of_denom hc hτ hw' hj
  have hw1 : ((-1 : ℝ) +ᵥ w).im = w.im := by simp
  have hQw := hQ ((-1 : ℝ) +ᵥ w) (by rw [hw1]; exact hwQ)
  have hQw' := hQ' ((-1 : ℝ) +ᵥ w) (by rw [hw1]; exact hwQ')
  have hMw := hM w hwM
  have hMw' := hM' w hwM'
  have hLw := norm_L_le_lin hw'
  set a := ‖(w : ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  rw [g3Minus_eq, norm_mul]
  have hc2 : ‖(2 * I / π : ℂ)‖ = 2 / π := by
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, mul_one]
  rw [hc2]
  have hin : ‖-L w * H4 τ w + L τ * (M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w)) +
      L_S τ * (((τ : ℂ) ^ 4)⁻¹ * (M0 (ModularGroup.S • τ) w -
        Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ w)))‖ ≤ B * (1 + a) ^ 2 := by
    have n1 := norm_add_le (-L w * H4 τ w + L τ * (M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w)))
      (L_S τ * (((τ : ℂ) ^ 4)⁻¹ * (M0 (ModularGroup.S • τ) w -
        Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ w))))
    have n2 := norm_add_le (-L w * H4 τ w) (L τ * (M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w)))
    rw [norm_mul, norm_mul] at n1
    rw [norm_mul, norm_mul, norm_neg] at n2
    have t1 : ‖L w‖ * ‖H4 τ w‖ ≤ KL * (1 + a) * K4 := by gcongr
    have t2 : ‖M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w)‖ ≤ KM + KQ :=
      (norm_sub_le _ _).trans (add_le_add hMw hQw)
    have t3 : ‖M0 (ModularGroup.S • τ) w - Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ w)‖ ≤
        KM' + KQ' := (norm_sub_le _ _).trans (add_le_add hMw' hQw')
    have t2' : ‖L τ‖ * ‖M0 τ w - Q0 τ ((-1 : ℝ) +ᵥ w)‖ ≤ ‖L τ‖ * (KM + KQ) := by gcongr
    have t3' : ‖L_S τ‖ * (‖((τ : ℂ) ^ 4)⁻¹‖ *
        ‖M0 (ModularGroup.S • τ) w - Q0 (ModularGroup.S • τ) ((-1 : ℝ) +ᵥ w)‖) ≤
        ‖L_S τ‖ * ‖((τ : ℂ) ^ 4)⁻¹‖ * (KM' + KQ') := by
      rw [← mul_assoc]; gcongr
    have hx1 : 1 ≤ 1 + a := by linarith
    have hx2 : 1 + a ≤ (1 + a) ^ 2 := by nlinarith
    have hx3 : 1 ≤ (1 + a) ^ 2 := by nlinarith
    have p1 : 0 ≤ KL * K4 := by positivity
    have p2 : 0 ≤ ‖L τ‖ * (KM + KQ) := by positivity
    have p3 : 0 ≤ ‖L_S τ‖ * ‖((τ : ℂ) ^ 4)⁻¹‖ * (KM' + KQ') := by positivity
    have q1 : KL * (1 + a) * K4 ≤ KL * K4 * (1 + a) ^ 2 := by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left hx2 p1
    have q2 : ‖L τ‖ * (KM + KQ) ≤ ‖L τ‖ * (KM + KQ) * (1 + a) ^ 2 := le_mul_of_one_le_right p2 hx3
    have q3 := le_mul_of_one_le_right p3 hx3
    have hB : B * (1 + a) ^ 2 = KL * K4 * (1 + a) ^ 2 + ‖L τ‖ * (KM + KQ) * (1 + a) ^ 2 +
        ‖L_S τ‖ * ‖((τ : ℂ) ^ 4)⁻¹‖ * (KM' + KQ') * (1 + a) ^ 2 := by simp only [B]; ring
    rw [hB]
    linarith
  have h2pi : 0 ≤ 2 / π := by positivity
  exact (mul_le_mul_of_nonneg_left hin h2pi).trans (le_of_eq (by ring))

/-- **Polynomial bound for `g3_s(τ, ·)` high up.** -/
private lemma Sector.exists_g3_high_bound (s : Sector) (τ : ℍ) (hτ : 1 / 2 ≤ τ.im)
    (hre : |τ.re| ≤ 1) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 / 2 ≤ Y₀ ∧ ∀ w : ℍ, Y₀ ≤ w.im →
      ‖s.g3 τ w‖ ≤ C * (1 + ‖(w : ℂ)‖) ^ 2 := by
  cases s
  · exact exists_g3Plus_high_bound τ hτ hre
  · exact exists_g3Minus_high_bound τ hτ

end SampleBounds4

section SampleShift

/-- A junction-box `τ` has no orbit point with imaginary part `≥ 7/5`. -/
private lemma junction_high_disjoint {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {z : ℍ}
    (hz : 7 / 5 ≤ z.im)
    (γ : SL(2, ℤ)) : z ≠ γ • τ := by
  intro heq
  obtain ⟨-, -, h3, h4⟩ := hτ
  have hτim : τ.im = (τ : ℂ).im := rfl
  obtain ⟨n, hn⟩ := orbit_hi_eq_vadd (τ := τ) (by linarith) γ (by rw [← heq]; linarith)
  rw [hn] at heq
  have : z.im = τ.im := by rw [heq]; simp
  linarith

private lemma junction_high_S_disjoint {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {z : ℍ}
    (hz : 7 / 5 ≤ z.im)
    (γ : SL(2, ℤ)) : ModularGroup.S • z ≠ γ • τ := by
  intro heq
  have heq' : z = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  exact junction_high_disjoint hτ hz _ heq'

private lemma Sector.differentiableAt_g3_high (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    {w : ℂ} (hw : 7 / 5 ≤ w.im) :
    DifferentiableAt ℂ (fun u => s.g3P .F τ (ofComplex u)) w := by
  have hw0 : 0 < w.im := by linarith
  exact s.differentiableAt_g3P_z .F (τ := τ) (z := ⟨w, hw0⟩)
    (junction_high_S_disjoint hτ (z := ⟨w, hw0⟩) hw)

private lemma Sector.continuousOn_g3_high_line (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    (m : ℤ) {Y : ℝ} :
    ContinuousOn (fun y : ℝ => s.g3P .F τ (ofComplex ((m : ℂ) + (y : ℂ) * I)))
      (Set.Icc (3 / 2) Y) := by
  intro y hy
  have hd := s.differentiableAt_g3_high hτ (w := (m : ℂ) + (y : ℂ) * I)
    (by simp; linarith [hy.1])
  exact (hd.continuousAt.comp_of_eq
    (by fun_prop : Continuous fun y : ℝ => (m : ℂ) + (y : ℂ) * I).continuousAt
      rfl).continuousWithinAt

/-- The left rectangle `[-1, 0] × [3/2, Y]` carries no pole. -/
private lemma Sector.high_rectL (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {Y : ℝ}
    (hY : 3 / 2 < Y) (r2 : ℝ) :
    ThorLVal (3 / 2) (s.g3P .F τ) r2 - ThorLVal Y (s.g3P .F τ) r2 +
        I * (∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) = 0 := by
  let E : ℂ → ℂ := fun w => cexp (π * I * w * (r2 : ℂ))
  let f : ℂ → ℂ := fun w => s.g3P .F τ (ofComplex (w + 1)) * E w
  let V : Set ℂ := {w : ℂ | -21 / 20 < w.re ∧ w.re < 1 / 20 ∧ 7 / 5 < w.im}
  let p : ℂ := (-1 / 2 : ℂ) + ((3 / 2 + Y) / 2 : ℝ) * I
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im))
  have hsub : Set.Icc (-1 : ℝ) 0 ×ℂ Set.Icc (3 / 2 : ℝ) Y ⊆ V := by
    rintro w ⟨⟨hw1, hw2⟩, ⟨hw3, -⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdV : ∀ w ∈ V, DifferentiableAt ℂ f w := by
    rintro w ⟨hw1, hw2, hw3⟩
    have hd := s.differentiableAt_g3_high hτ (w := w + 1) (by simp; linarith)
    have hd' : DifferentiableAt ℂ (fun w => s.g3P .F τ (ofComplex (w + 1))) w :=
      DifferentiableAt.comp (g := fun u => s.g3P .F τ (ofComplex u)) w hd
        (differentiableAt_id.add_const 1)
    exact hd'.mul (by fun_prop : DifferentiableAt ℂ E w)
  have hpV : p ∈ V := ⟨by simp [p]; norm_num, by simp [p]; norm_num, by simp [p]; linarith⟩
  have hres : ∃ L : ℂ, Tendsto (fun w => f w - 0 / (w - p)) (𝓝[≠] p) (𝓝 L) :=
    ⟨f p, by simpa using ((hdV p hpV).continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩
  have hrect := integral_boundary_rect_eq_residue_of_simple_pole (a := -1) (b := 0)
    (y₁ := 3 / 2) (y₂ := Y) (V := V) (f := f) (p := p) (c := 0)
    (by simp [p]; norm_num) (by simp [p]; norm_num) (by simp [p]; linarith)
    (by simp [p]; linarith) hV hsub (fun w hw => (hdV w hw.1).differentiableWithinAt) hres
  rw [mul_zero] at hrect
  have hhor : ∀ Y : ℝ,
      ThorLVal Y (s.g3P .F τ) r2 = ∫ x in (-1 : ℝ)..0, f ((x : ℂ) + (Y : ℂ) * I) := by
    intro Y
    unfold ThorLVal
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, E]
    rw [show ((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I = (x : ℂ) + (Y : ℂ) * I + 1 by push_cast; ring]
  have hv0 : ∫ y in (3 / 2 : ℝ)..Y, f (((0 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_zero, zero_add]
    rw [add_comm]
  have hv1 : ∫ y in (3 / 2 : ℝ)..Y, f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_neg, Complex.ofReal_one, neg_add_cancel_comm]
  rw [hhor, hhor, ← hv0, ← hv1]
  linear_combination hrect

end SampleShift

section SampleShift2

/-- The right rectangle `[0, 1] × [3/2, Y]` carries no pole. -/
private lemma Sector.high_rectR (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {Y : ℝ}
    (hY : 3 / 2 < Y) (r2 : ℝ) :
    -ThorRVal (3 / 2) (s.g3P .F τ) r2 + ThorRVal Y (s.g3P .F τ) r2 +
        I * (∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
          cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) = 0 := by
  let E : ℂ → ℂ := fun w => cexp (π * I * w * (r2 : ℂ))
  let f : ℂ → ℂ := fun w => s.g3P .F τ (ofComplex (w - 1)) * E w
  let V : Set ℂ := {w : ℂ | -1 / 20 < w.re ∧ w.re < 21 / 20 ∧ 7 / 5 < w.im}
  let p : ℂ := (1 / 2 : ℂ) + ((3 / 2 + Y) / 2 : ℝ) * I
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im))
  have hsub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (3 / 2 : ℝ) Y ⊆ V := by
    rintro w ⟨⟨hw1, hw2⟩, ⟨hw3, -⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdV : ∀ w ∈ V, DifferentiableAt ℂ f w := by
    rintro w ⟨hw1, hw2, hw3⟩
    have hd := s.differentiableAt_g3_high hτ (w := w - 1) (by simp; linarith)
    have hd' : DifferentiableAt ℂ (fun w => s.g3P .F τ (ofComplex (w - 1))) w :=
      DifferentiableAt.comp (g := fun u => s.g3P .F τ (ofComplex u)) w hd
        (differentiableAt_id.sub_const 1)
    exact hd'.mul (by fun_prop : DifferentiableAt ℂ E w)
  have hpV : p ∈ V := ⟨by simp [p]; norm_num, by simp [p]; norm_num, by simp [p]; linarith⟩
  have hres : ∃ L : ℂ, Tendsto (fun w => f w - 0 / (w - p)) (𝓝[≠] p) (𝓝 L) :=
    ⟨f p, by simpa using ((hdV p hpV).continuousAt.tendsto).mono_left nhdsWithin_le_nhds⟩
  have hrect := integral_boundary_rect_eq_residue_of_simple_pole (a := 0) (b := 1)
    (y₁ := 3 / 2) (y₂ := Y) (V := V) (f := f) (p := p) (c := 0)
    (by simp [p]) (by simp [p]; norm_num) (by simp [p]; linarith)
    (by simp [p]; linarith) hV hsub (fun w hw => (hdV w hw.1).differentiableWithinAt) hres
  rw [mul_zero] at hrect
  have hhor : ∀ Y : ℝ,
      ThorRVal Y (s.g3P .F τ) r2 = -∫ x in (0 : ℝ)..1, f ((x : ℂ) + (Y : ℂ) * I) := by
    intro Y
    unfold ThorRVal
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, E]
    rw [show ((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I = (x : ℂ) + (Y : ℂ) * I - 1 by push_cast; ring]
  have hv1 : ∫ y in (3 / 2 : ℝ)..Y, f (((1 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_one, add_sub_cancel_left]
  have hv0 : ∫ y in (3 / 2 : ℝ)..Y, f (((0 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (3 / 2 : ℝ)..Y, s.g3P .F τ (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
        cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_zero, zero_add]
    rw [sub_eq_neg_add]
  rw [hhor, hhor, ← hv1, ← hv0]
  linear_combination hrect

private lemma im_S_smul_I_mul {u : ℝ} (hu : 0 < u) :
    (ModularGroup.S • (⟨I * (u : ℂ), by simpa using hu⟩ : ℍ)).im = u⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  change ((-(I * (u : ℂ)))⁻¹).im = u⁻¹
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [show (-(I * (u : ℂ)))⁻¹ = I * ((u⁻¹ : ℝ) : ℂ) by
    push_cast; field_simp; rw [Complex.I_sq]]
  simp

/-- On `[a, 2/3]` (`0 < a`), the kernel `Φ_s(τ, iu)` of a junction-box `τ` is continuous. -/
private lemma Sector.continuousOn_phi_axis_low (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => s.kerP .F τ (ofComplex (I * (u : ℂ)))) (Set.Icc a (2 / 3)) := by
  intro u hu
  have hu0 : 0 < u := ha.trans_le hu.1
  refine (s.continuousAt_kerP_comp .F (f := fun u : ℝ => I * (u : ℂ))
    (by fun_prop : Continuous fun u : ℝ => I * (u : ℂ)).continuousAt (by simpa using hu0)
    (fun γ heq => ?_)).continuousWithinAt
  have hS := junction_high_disjoint hτ (z := ModularGroup.S • ⟨I * (u : ℂ), by simpa using hu0⟩)
    (by rw [im_S_smul_I_mul hu0]; rw [le_inv_comm₀ (by norm_num) hu0]; linarith [hu.2])
    (ModularGroup.S * γ)
  apply hS
  rw [mul_smul, ← heq]

end SampleShift2

section SampleShift3

private lemma continuousOn_vert_factors {r2 a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹) (Set.Icc a b) ∧
      ContinuousOn (fun u : ℝ => cexp (-π * (r2 : ℂ) / (u : ℂ))) (Set.Icc a b) := by
  have hne : ∀ u ∈ Set.Icc a b, (u : ℂ) ≠ 0 := fun u hu => by
    exact_mod_cast (ha.trans_le hu.1).ne'
  refine ⟨(Complex.continuous_ofReal.pow 4).continuousOn.inv₀ fun u hu => pow_ne_zero _ (hne u hu),
    ?_⟩
  exact (continuousOn_const.div Complex.continuous_ofReal.continuousOn hne).cexp

/-- Integrability of the vertical-ray integrand of `Φ_s(τ, ·)` on `(Y⁻¹, ∞)` for a junction-box
`τ` and `Y > 3/2`. -/
private lemma Sector.integrableOn_vert_junction (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    {Y r2 : ℝ} (hY : 3 / 2 < Y) (hr2 : 0 ≤ r2) :
    IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP .F τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi Y⁻¹) volume := by
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτre : τ.re = (τ : ℂ).re := rfl
  have hτim : τ.im = (τ : ℂ).im := rfl
  have hr1 : 1 / 25 ≤ |τ.re| := by rw [abs_of_pos (by linarith)]; linarith
  have hr2' : |τ.re| ≤ 7 / 8 := by rw [abs_of_pos (by linarith)]; linarith
  have hi1 : 7 / 10 ≤ τ.im := by linarith
  have hi2 : τ.im ≤ 7 / 5 := by linarith
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_lo_phi_on_ray
  have hbd' : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (2 / 3 : ℝ))),
      ‖s.kerP .F τ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (2 / 3 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    exact hbd τ hr1 hr2' hi1 hi2 u hu0 (by linarith)
  have hY0 : 0 < Y := by linarith
  have hYinv : Y⁻¹ < 2 / 3 := by
    rw [inv_lt_comm₀ hY0 (by norm_num)]; linarith
  have hint_hi : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP .F τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi (2 / 3 : ℝ)) volume :=
    integrableOn_vert_integrand (C := C) (by norm_num) hr2
      (s.aestronglyMeasurable_kerP_ray_off .F hr1 hr2' hi1 (by norm_num)) hbd'
  have hint_lo : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP .F τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioc Y⁻¹ (2 / 3)) volume := by
    obtain ⟨c1, c2⟩ := continuousOn_vert_factors (r2 := r2) (b := 2 / 3) (inv_pos.mpr hY0)
    exact ((c1.mul (s.continuousOn_phi_axis_low hτ (inv_pos.mpr hY0))).mul
      c2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← Set.Ioc_union_Ioi_eq_Ioi hYinv.le]
  exact hint_lo.union hint_hi

/-- **Height independence above `τ`.** For a junction-box `τ` the rectangular operator of `Φ_s`
does not change when the horizontal segments move from height `3/2` to any `Y > 3/2`. -/
private lemma Sector.trect_three_halves_eq_high (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    {Y r2 : ℝ} (hY : 3 / 2 < Y) (hr2 : 0 ≤ r2) :
    TrectVal s (3 / 2) (s.kerP .F τ) (s.g3P .F τ) r2 =
      TrectVal s Y (s.kerP .F τ) (s.g3P .F τ) r2 := by
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτre : τ.re = (τ : ℂ).re := rfl
  have hτim : τ.im = (τ : ℂ).im := rfl
  have hr1 : 1 / 25 ≤ |τ.re| := by rw [abs_of_pos (by linarith)]; linarith
  have hr2' : |τ.re| ≤ 7 / 8 := by rw [abs_of_pos (by linarith)]; linarith
  have hi1 : 7 / 10 ≤ τ.im := by linarith
  have hi2 : τ.im ≤ 7 / 5 := by linarith
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_lo_phi_on_ray
  have hbd' : ∀ a : ℝ, 2 / 3 ≤ a → ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi a)),
      ‖s.kerP .F τ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) := by
    intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : a < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    exact hbd τ hr1 hr2' hi1 hi2 u hu0 (by linarith)
  have hint_v := s.integrableOn_vert_junction hτ hY hr2
  have hint_u := ((integrableOn_ray_integrands (C := C) hr2
    (s.aestronglyMeasurable_kerP_ray_off .F hr1 hr2' hi1 one_pos)
    (hbd' 1 (by norm_num))).2).mono_set (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 3 / 2))
  have hEc : Continuous fun y : ℝ => cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by fun_prop
  have hL := ((s.continuousOn_g3_high_line hτ 1 (Y := Y)).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume) hY.le
  have hR := ((s.continuousOn_g3_high_line hτ (-1) (Y := Y)).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume) hY.le
  have h0 := ((s.continuousOn_g3_high_line hτ 0 (Y := Y)).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume) hY.le
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, zero_add] at hL hR h0
  have key := TrectVal_sub_eq_of_rect_integrals s (Y₁ := 3 / 2) (Y₂ := Y) (by norm_num) hY
    (φ := s.kerP .F τ) (g3 := s.g3P .F τ) (r2 := r2) (resL := 0) (resR := 0)
    (s.g3P_def .F τ) (s.g3P_second_diff .F τ)
    hint_v hint_u hL hR h0 (s.high_rectL hτ hY r2) (s.high_rectR hτ hY r2)
  rw [sub_self, mul_zero, sub_eq_zero] at key
  exact key

end SampleShift3

section SampleEst

private lemma norm_cexp_pi_I_mul (w : ℂ) (r : ℝ) :
    ‖cexp (π * I * w * (r : ℂ))‖ = Real.exp (-π * w.im * r) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- Lipschitz bound in `r` for `r ↦ e^{πiwr}` on `[c, ∞)`, `Im w ≥ 0`. -/
private lemma norm_cexp_sub_cexp_le {w : ℂ} (hw : 0 ≤ w.im) {a b c : ℝ} (ha : c ≤ a) (hb : c ≤ b) :
    ‖cexp (π * I * w * (a : ℂ)) - cexp (π * I * w * (b : ℂ))‖ ≤
      π * ‖w‖ * |a - b| * Real.exp (-π * w.im * c) := by
  wlog hab : b ≤ a generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]; exact this hb ha (le_of_not_ge hab)
  have hd : ∀ x ∈ Set.Icc b a, HasDerivWithinAt (fun r : ℝ => cexp (π * I * w * (r : ℂ)))
      (cexp (π * I * w * (x : ℂ)) * (π * I * w)) (Set.Icc b a) x := by
    intro x _
    have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (π * I * w)).cexp
    simpa using h.hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Ico b a,
      ‖cexp (π * I * w * (x : ℂ)) * (π * I * w)‖ ≤ π * ‖w‖ * Real.exp (-π * w.im * c) := by
    intro x hx
    rw [norm_mul, norm_cexp_pi_I_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    have : Real.exp (-π * w.im * x) ≤ Real.exp (-π * w.im * c) := by
      apply Real.exp_le_exp.mpr
      have : c ≤ x := hb.trans hx.1
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hw]
    have h0 : 0 ≤ π * ‖w‖ := by positivity
    nlinarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd a ⟨hab, le_rfl⟩
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The ray factor `e^{-πir²} + e^{πir²} - 2` vanishes to second order at `r² = 2m`. -/
private lemma norm_ray_factor_le (m : ℕ) (r2 : ℝ) :
    ‖cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2‖ ≤ π ^ 2 * (r2 - 2 * m) ^ 2 := by
  have hcos : cexp (-π * I * (r2 : ℂ)) + cexp (π * I * (r2 : ℂ)) - 2 =
      ((2 * (Real.cos (π * (r2 - 2 * m)) - 1) : ℝ) : ℂ) := by
    have h1 : Real.cos (π * (r2 - 2 * m)) = Real.cos (π * r2) := by
      rw [show π * (r2 - 2 * m) = π * r2 - (m : ℕ) * (2 * π) by ring]
      exact Real.cos_sub_nat_mul_two_pi _ _
    rw [h1]
    push_cast
    rw [Complex.cos, show (π : ℂ) * r2 * I = π * I * r2 by ring,
      show -((π : ℂ) * r2) * I = -π * I * r2 by ring]
    ring
  rw [hcos, Complex.norm_real, Real.norm_eq_abs]
  have hc := Real.one_sub_sq_div_two_le_cos (x := π * (r2 - 2 * m))
  have hc1 := Real.cos_le_one (π * (r2 - 2 * m))
  rw [abs_of_nonpos (by linarith)]
  nlinarith

end SampleEst

section SampleEst2

/-- Estimates for a horizontal segment integral `∫_l^{l+1} g(x) e^{πi(x+iY)r} dx`. -/
private lemma seg_est {g : ℝ → ℂ} {l Y M a b : ℝ} (hY : 0 ≤ Y) (hl : -1 ≤ l) (hl0 : l ≤ 0)
    (hg : ContinuousOn g (Set.Icc l (l + 1))) (hM : ∀ x ∈ Set.Icc l (l + 1), ‖g x‖ ≤ M)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖(∫ x in l..l + 1, g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (a : ℂ))) -
        ∫ x in l..l + 1, g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (b : ℂ))‖ ≤
      M * (π * (1 + Y)) * |a - b| * Real.exp (-π * Y) ∧
    ‖∫ x in l..l + 1, g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (a : ℂ))‖ ≤
      M * Real.exp (-π * Y) := by
  have hll : l ≤ l + 1 := by linarith
  have hE : ∀ r : ℝ, Continuous fun x : ℝ => cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r : ℂ)) :=
    fun r => by fun_prop
  have hi : ∀ r : ℝ, IntervalIntegrable
      (fun x : ℝ => g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r : ℂ))) volume l (l + 1) :=
    fun r => (hg.mul (hE r).continuousOn).intervalIntegrable_of_Icc hll
  have hx : ∀ x ∈ Set.uIoc l (l + 1), x ∈ Set.Icc l (l + 1) ∧ |x| ≤ 1 := by
    intro x hx
    rw [Set.uIoc_of_le hll] at hx
    exact ⟨⟨hx.1.le, hx.2⟩, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hw : ∀ x : ℝ, |x| ≤ 1 → ‖(x : ℂ) + (Y : ℂ) * I‖ ≤ 1 + Y := by
    intro x hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY]
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM l ⟨le_rfl, hll⟩)
  constructor
  · rw [← intervalIntegral.integral_sub (hi a) (hi b)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := l + 1)
      (C := M * (π * (1 + Y)) * |a - b| * Real.exp (-π * Y))
      (f := fun x : ℝ => g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (a : ℂ)) -
        g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (b : ℂ))) (fun x hxx => by
      obtain ⟨hxI, hx1⟩ := hx x hxx
      rw [← mul_sub, norm_mul]
      have h1 := norm_cexp_sub_cexp_le (w := (x : ℂ) + (Y : ℂ) * I) (by simpa using hY) ha hb
      have him : ((x : ℂ) + (Y : ℂ) * I).im = Y := by simp
      rw [him, mul_one] at h1
      have h2 : π * ‖(x : ℂ) + (Y : ℂ) * I‖ * |a - b| * Real.exp (-π * Y) ≤
          π * (1 + Y) * |a - b| * Real.exp (-π * Y) := by
        gcongr; exact hw x hx1
      calc ‖g x‖ * ‖_‖ ≤ M * (π * (1 + Y) * |a - b| * Real.exp (-π * Y)) := by
            gcongr
            · exact hM x hxI
            · exact h1.trans h2
        _ = M * (π * (1 + Y)) * |a - b| * Real.exp (-π * Y) := by ring)
    rw [show l + 1 - l = 1 by ring, abs_one, mul_one] at this
    exact this
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := l + 1)
      (C := M * Real.exp (-π * Y))
      (f := fun x : ℝ => g x * cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (a : ℂ))) (fun x hxx => by
      obtain ⟨hxI, -⟩ := hx x hxx
      rw [norm_mul, norm_cexp_pi_I_mul]
      have him : ((x : ℂ) + (Y : ℂ) * I).im = Y := by simp
      rw [him]
      have he : Real.exp (-π * Y * a) ≤ Real.exp (-π * Y) :=
        Real.exp_le_exp.mpr (by
          have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg Real.pi_pos.le hY)
          nlinarith)
      exact mul_le_mul (hM x hxI) he (by positivity) hM0)
    rw [show l + 1 - l = 1 by ring, abs_one, mul_one] at this
    exact this

private lemma mul_exp_neg_le_one (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos (-x)
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- Estimates for the upper axis integral `TupVal Y φ r`, given `‖φ(it)‖ ≤ C e^{-πt}`. -/
private lemma up_est {φ : ℍ → ℂ} {C Y a b : ℝ} (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (hmeas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (1 : ℝ))))
    (hbd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ‖TupVal Y φ a - TupVal Y φ b‖ ≤ 2 * (C * |a - b| * (Real.exp (-π * Y) / π)) ∧
      ‖TupVal Y φ a‖ ≤ 2 * (C * (Real.exp (-π * Y) / π)) := by
  have hsub : Set.Ioi Y ⊆ Set.Ioi 1 := Set.Ioi_subset_Ioi hY
  have hint : ∀ r : ℝ, 0 ≤ r → IntegrableOn
      (fun t : ℝ => φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r : ℂ))) (Set.Ioi Y) :=
    fun r hr => ((integrableOn_ray_integrands hr hmeas hbd).2).mono_set hsub
  have hbdY : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) ∧ Y < u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hbd,
      ae_restrict_mem measurableSet_Ioi] with u h1 h2 using ⟨h1, h2⟩
  have hexpI : IntegrableOn (fun t : ℝ => Real.exp (-π * t)) (Set.Ioi Y) :=
    exp_neg_integrableOn_Ioi Y Real.pi_pos
  have hval : ∫ t in Set.Ioi Y, Real.exp (-π * t) = Real.exp (-π * Y) / π := by
    rw [integral_exp_mul_Ioi (by linarith [Real.pi_pos]) Y]; field_simp
  have hcx : ∀ t r : ℝ, cexp (-π * (t : ℂ) * (r : ℂ)) = cexp (π * I * (I * (t : ℂ)) * (r : ℂ)) := by
    intro t r; congr 1; ring_nf; rw [Complex.I_sq]; ring
  constructor
  · unfold TupVal
    rw [← mul_sub, ← integral_sub (hint a (by linarith)) (hint b (by linarith)), norm_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    gcongr
    have hb' : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Y)),
        ‖φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (a : ℂ)) -
          φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (b : ℂ))‖ ≤
        C * |a - b| * Real.exp (-π * t) := by
      filter_upwards [hbdY] with t ⟨ht, htY⟩
      have ht0 : 0 < t := by linarith
      rw [← mul_sub, norm_mul, hcx, hcx]
      have h1 := norm_cexp_sub_cexp_le (w := I * (t : ℂ)) (by simp; linarith) ha hb
      have hn : ‖I * (t : ℂ)‖ = t := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have him : (I * (t : ℂ)).im = t := by simp
      rw [hn, him, mul_one] at h1
      have hk := mul_exp_neg_le_one (π * t)
      have hE : 0 ≤ Real.exp (-π * t) := (Real.exp_pos _).le
      calc ‖φ (ofComplex (I * (t : ℂ)))‖ * ‖_‖
          ≤ (C * Real.exp (-π * t)) * (π * t * |a - b| * Real.exp (-π * t)) :=
            mul_le_mul ht h1 (norm_nonneg _) (by positivity)
        _ = C * |a - b| * Real.exp (-π * t) * ((π * t) * Real.exp (-(π * t))) := by
            rw [show -(π * t) = -π * t by ring]; ring
        _ ≤ C * |a - b| * Real.exp (-π * t) * 1 := by gcongr
        _ = C * |a - b| * Real.exp (-π * t) := mul_one _
    refine (norm_integral_le_of_norm_le (hexpI.const_mul (C * |a - b|)) hb').trans (le_of_eq ?_)
    rw [integral_const_mul, hval]
  · unfold TupVal
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    gcongr
    have hb' : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi Y)),
        ‖φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (a : ℂ))‖ ≤ C * Real.exp (-π * t) := by
      filter_upwards [hbdY] with t ⟨ht, htY⟩
      have ht0 : 0 < t := by linarith
      rw [norm_mul, hcx, norm_cexp_pi_I_mul]
      have him : (I * (t : ℂ)).im = t := by simp
      rw [him]
      have : Real.exp (-π * t * a) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg (mul_nonneg Real.pi_pos.le ht0.le) (by linarith : (0 : ℝ) ≤ a)
        nlinarith)
      calc ‖φ (ofComplex (I * (t : ℂ)))‖ * Real.exp (-π * t * a)
          ≤ C * Real.exp (-π * t) * 1 :=
            mul_le_mul ht this (Real.exp_pos _).le (by positivity)
        _ = C * Real.exp (-π * t) := mul_one _
    refine (norm_integral_le_of_norm_le (hexpI.const_mul C) hb').trans (le_of_eq ?_)
    rw [integral_const_mul, hval]

end SampleEst2

section SampleHigh

/-- `K (2 + Y)³ e^{-πY}` becomes as small as wanted for large `Y`. -/
private lemma exists_rho_le {K : ℝ} (hK : 0 ≤ K) (Y₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, Y₁ ≤ Y ∧ 2 ≤ Y ∧ K * (2 + Y) ^ 3 * Real.exp (-π * Y) ≤ ε := by
  refine ⟨max (max Y₁ 2) (192 * K / ε + 1), le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  set Y := max (max Y₁ 2) (192 * K / ε + 1)
  have hY2 : 2 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hYK : 192 * K / ε + 1 ≤ Y := le_max_right _ _
  have hY0 : 0 < Y := by linarith
  have h4 := Real.pow_div_factorial_le_exp Y hY0.le 4
  norm_num [Nat.factorial] at h4
  have he1 : Real.exp (-π * Y) ≤ Real.exp (-Y) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi])
  have he2 : Real.exp (-Y) ≤ 24 / Y ^ 4 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hp : (2 + Y) ^ 3 ≤ 8 * Y ^ 3 := by
    have : 2 + Y ≤ 2 * Y := by linarith
    calc (2 + Y) ^ 3 ≤ (2 * Y) ^ 3 := by gcongr
      _ = 8 * Y ^ 3 := by ring
  have hprod : (2 + Y) ^ 3 * Real.exp (-π * Y) ≤ 192 / Y := by
    calc (2 + Y) ^ 3 * Real.exp (-π * Y) ≤ (8 * Y ^ 3) * (24 / Y ^ 4) :=
          mul_le_mul hp (he1.trans he2) (Real.exp_pos _).le (by positivity)
      _ = 192 / Y := by field_simp; ring
  calc K * (2 + Y) ^ 3 * Real.exp (-π * Y) = K * ((2 + Y) ^ 3 * Real.exp (-π * Y)) := by ring
    _ ≤ K * (192 / Y) := mul_le_mul_of_nonneg_left hprod hK
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hY0]
      have : 192 * K / ε ≤ Y := by linarith
      rw [div_le_iff₀ hε] at this
      linarith

/-- Bound for `g3_s(τ, t + iY)`, `|t| ≤ 1`, high up. -/
private lemma Sector.norm_g3_line_le (s : Sector) {τ : ℍ} {C Y₀ Y t : ℝ}
    (hg : ∀ w : ℍ, Y₀ ≤ w.im → ‖s.g3 τ w‖ ≤ C * (1 + ‖(w : ℂ)‖) ^ 2) (hC : 0 ≤ C)
    (hY₀ : 1 / 2 ≤ Y₀) (hY : Y₀ ≤ Y) (ht : |t| ≤ 1) :
    ‖s.g3P .F τ (ofComplex ((t : ℂ) + (Y : ℂ) * I))‖ ≤ C * (2 + Y) ^ 2 := by
  have h0 : 0 < ((t : ℂ) + (Y : ℂ) * I).im := by simp; linarith
  have hw : ((ofComplex ((t : ℂ) + (Y : ℂ) * I) : ℍ) : ℂ) = (t : ℂ) + (Y : ℂ) * I := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]
  have him : Y₀ ≤ (ofComplex ((t : ℂ) + (Y : ℂ) * I)).im := by
    change Y₀ ≤ ((ofComplex ((t : ℂ) + (Y : ℂ) * I) : ℍ) : ℂ).im
    rw [hw]; simpa using hY
  refine (hg _ him).trans ?_
  rw [hw]
  have hn : ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ 1 + Y := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
    linarith
  have h1 : 0 ≤ 1 + ‖(t : ℂ) + (Y : ℂ) * I‖ := by positivity
  have h2 : 1 + ‖(t : ℂ) + (Y : ℂ) * I‖ ≤ 2 + Y := by linarith
  gcongr

private lemma Sector.continuousOn_g3_seg (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {Y : ℝ}
    (hY : 7 / 5 ≤ Y) (c l : ℝ) :
    ContinuousOn (fun x : ℝ => s.g3P .F τ (ofComplex (((x + c : ℝ) : ℂ) + (Y : ℂ) * I)))
      (Set.Icc l (l + 1)) := by
  intro x _
  have hd := s.differentiableAt_g3_high hτ (w := ((x + c : ℝ) : ℂ) + (Y : ℂ) * I)
    (by simp; linarith)
  exact (hd.continuousAt.comp_of_eq
    (by fun_prop : Continuous fun x : ℝ => ((x + c : ℝ) : ℂ) + (Y : ℂ) * I).continuousAt
      rfl).continuousWithinAt

/-- **High-contour estimates.** For a junction-box `τ` the upper part
`R_Y = I_horL + I_horR + I_up` of the rectangular operator of `Φ_s` is `O((2+Y)³ e^{-πY})`, and
so is its Lipschitz constant in `r² ≥ 1`. -/
private lemma Sector.exists_junction_high_est (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) :
    ∃ K Y₁ : ℝ, 0 ≤ K ∧ 3 / 2 ≤ Y₁ ∧ ∀ Y, Y₁ ≤ Y → ∀ a b : ℝ, 1 ≤ a → 1 ≤ b →
      ‖(ThorLVal Y (s.g3P .F τ) a + ThorRVal Y (s.g3P .F τ) a + TupVal Y (s.kerP .F τ) a) -
        (ThorLVal Y (s.g3P .F τ) b + ThorRVal Y (s.g3P .F τ) b + TupVal Y (s.kerP .F τ) b)‖ ≤
          K * (2 + Y) ^ 3 * Real.exp (-π * Y) * |a - b| ∧
      ‖ThorLVal Y (s.g3P .F τ) a + ThorRVal Y (s.g3P .F τ) a + TupVal Y (s.kerP .F τ) a‖ ≤
          K * (2 + Y) ^ 3 * Real.exp (-π * Y) := by
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτre : τ.re = (τ : ℂ).re := rfl
  have hτim : τ.im = (τ : ℂ).im := rfl
  have hr1 : 1 / 25 ≤ |τ.re| := by rw [abs_of_pos (by linarith)]; linarith
  have hr2' : |τ.re| ≤ 7 / 8 := by rw [abs_of_pos (by linarith)]; linarith
  have hi1 : 7 / 10 ≤ τ.im := by linarith
  have hi2 : τ.im ≤ 7 / 5 := by linarith
  obtain ⟨C, Y₀, hC, hY₀, hg⟩ := s.exists_g3_high_bound τ (by linarith) (by linarith)
  obtain ⟨Cφ, hCφ, hbdφ⟩ := s.exists_bound_lo_phi_on_ray
  have hbd1 : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖s.kerP .F τ (ofComplex (I * (u : ℂ)))‖ ≤ Cφ * Real.exp (-π * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    exact hbdφ τ hr1 hr2' hi1 hi2 u hu0 (by linarith)
  have hmeas := s.aestronglyMeasurable_kerP_ray_off .F hr1 hr2' hi1 one_pos
  refine ⟨2 * C * π + 2 * Cφ, max Y₀ (3 / 2), by positivity, le_max_right _ _, ?_⟩
  intro Y hY a b ha hb
  have hYY₀ : Y₀ ≤ Y := le_trans (le_max_left _ _) hY
  have hY32 : 3 / 2 ≤ Y := le_trans (le_max_right _ _) hY
  have hY0 : 0 ≤ Y := by linarith
  set e := Real.exp (-π * Y) with he_def
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hM0 : 0 ≤ C * (2 + Y) ^ 2 := by positivity
  -- left segment
  have hbL : ∀ x ∈ Set.Icc (-1 : ℝ) (-1 + 1),
      ‖s.g3P .F τ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I))‖ ≤ C * (2 + Y) ^ 2 := by
    intro x hx
    exact s.norm_g3_line_le hg hC hY₀ hYY₀ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  obtain ⟨sL1, sL2⟩ := seg_est (l := -1) (a := a) (b := b) hY0 le_rfl (by norm_num)
    (s.continuousOn_g3_seg hτ (by linarith) 1 (-1)) hbL ha hb
  -- right segment
  have hbR : ∀ x ∈ Set.Icc (0 : ℝ) (0 + 1),
      ‖s.g3P .F τ (ofComplex (((x + -1 : ℝ) : ℂ) + (Y : ℂ) * I))‖ ≤ C * (2 + Y) ^ 2 := by
    intro x hx
    exact s.norm_g3_line_le hg hC hY₀ hYY₀ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  obtain ⟨sR1, sR2⟩ := seg_est (l := 0) (a := a) (b := b) hY0 (by norm_num) le_rfl
    (s.continuousOn_g3_seg hτ (by linarith) (-1) 0) hbR ha hb
  -- up integral
  obtain ⟨u1, u2⟩ := up_est (Y := Y) hCφ.le (by linarith) hmeas hbd1 ha hb
  rw [show (-1 : ℝ) + 1 = 0 by norm_num] at sL1 sL2
  rw [zero_add] at sR1 sR2
  simp only [← sub_eq_add_neg] at sR1 sR2
  have hL : ∀ r, ThorLVal Y (s.g3P .F τ) r = ∫ x in (-1 : ℝ)..0,
      s.g3P .F τ (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r : ℂ)) := fun r => rfl
  have hR : ∀ r, ThorRVal Y (s.g3P .F τ) r = -∫ x in (0 : ℝ)..1,
      s.g3P .F τ (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r : ℂ)) := fun r => rfl
  have hpi : 1 ≤ π := by linarith [Real.two_le_pi]
  have hP1 : 1 ≤ (2 + Y) ^ 3 := one_le_pow₀ (by linarith)
  have hP2 : (2 + Y) ^ 2 ≤ (2 + Y) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hP3 : (2 + Y) ^ 2 * (1 + Y) ≤ (2 + Y) ^ 3 := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdiv : e / π ≤ e := div_le_self he0 hpi
  have hab := abs_nonneg (a - b)
  constructor
  · rw [hL, hL, hR, hR]
    have heq : ∀ A B P Q U V : ℂ, (A + -P + U) - (B + -Q + V) = (A - B) - (P - Q) + (U - V) :=
      fun _ _ _ _ _ _ => by ring
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add sL1 sR1) u1).trans ?_
    have k1 : C * (2 + Y) ^ 2 * (π * (1 + Y)) * |a - b| * e ≤
        C * π * (2 + Y) ^ 3 * e * |a - b| := by
      calc C * (2 + Y) ^ 2 * (π * (1 + Y)) * |a - b| * e
          = (C * π * e * |a - b|) * ((2 + Y) ^ 2 * (1 + Y)) := by ring
        _ ≤ (C * π * e * |a - b|) * (2 + Y) ^ 3 :=
            mul_le_mul_of_nonneg_left hP3 (by positivity)
        _ = _ := by ring
    have k2 : 2 * (Cφ * |a - b| * (e / π)) ≤ 2 * Cφ * (2 + Y) ^ 3 * e * |a - b| := by
      calc 2 * (Cφ * |a - b| * (e / π)) ≤ 2 * (Cφ * |a - b| * (e * (2 + Y) ^ 3)) := by
            gcongr; exact hdiv.trans (le_mul_of_one_le_right he0 hP1)
        _ = _ := by ring
    nlinarith [k1, k2]
  · rw [hL, hR]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_neg]
    refine (add_le_add (add_le_add sL2 sR2) u2).trans ?_
    have k1 : C * (2 + Y) ^ 2 * e ≤ C * π * (2 + Y) ^ 3 * e := by
      have : (2 + Y) ^ 2 ≤ π * (2 + Y) ^ 3 := hP2.trans (le_mul_of_one_le_left (by positivity) hpi)
      calc C * (2 + Y) ^ 2 * e = (C * e) * (2 + Y) ^ 2 := by ring
        _ ≤ (C * e) * (π * (2 + Y) ^ 3) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have k2 : 2 * (Cφ * (e / π)) ≤ 2 * Cφ * (2 + Y) ^ 3 * e := by
      calc 2 * (Cφ * (e / π)) ≤ 2 * (Cφ * (e * (2 + Y) ^ 3)) := by
            gcongr; exact hdiv.trans (le_mul_of_one_le_right he0 hP1)
        _ = _ := by ring
    nlinarith [k1, k2]

end SampleHigh

section SampleZero

private lemma ray_factor_eq_zero (m : ℕ) :
    cexp (-π * I * ((2 * m : ℝ) : ℂ)) + cexp (π * I * ((2 * m : ℝ) : ℂ)) - 2 = 0 := by
  have h := norm_ray_factor_le m (2 * m)
  have h0 : π ^ 2 * ((2 * m : ℝ) - 2 * m) ^ 2 = 0 := by ring
  rw [h0] at h
  exact norm_le_zero_iff.mp h

private lemma Sector.traysVal_two_mul (s : Sector) (Y : ℝ) (φ : ℍ → ℂ) (m : ℕ) :
    TraysVal s Y φ (2 * m) = 0 := by
  rw [TraysVal, ray_factor_eq_zero, zero_mul]

private lemma trectVal_eq_half (s : Sector) (Y : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) :
    TrectVal s Y φ g3 r2 = (1 / 2 : ℂ) *
      (TraysVal s Y φ r2 + (ThorLVal Y g3 r2 + ThorRVal Y g3 r2 + TupVal Y φ r2)) := by
  rw [TrectVal]; ring

/-- **Sample values vanish.** The `3/2`-height rectangular operator of `Φ_s` vanishes at
`r² = 2m`, `m ≥ 1`, for a junction-box `τ`. -/
private lemma Sector.trect_three_halves_two_mul (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    {m : ℕ} (hm : 1 ≤ m) :
    TrectVal s (3 / 2) (s.kerP .F τ) (s.g3P .F τ) (2 * m) = 0 := by
  obtain ⟨K, Y₁, hK, hY₁, hest⟩ := s.exists_junction_high_est hτ
  have hm1 : (1 : ℝ) ≤ 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  obtain ⟨Y, hY, hY2, hρ⟩ := exists_rho_le hK (max Y₁ 2) hpos
  have hYY₁ : Y₁ ≤ Y := le_trans (le_max_left _ _) hY
  have hY32 : 3 / 2 < Y := by linarith [le_trans (le_max_right _ _) hY]
  have hval := (hest Y hYY₁ (2 * m) (2 * m) hm1 hm1).2
  have heq := s.trect_three_halves_eq_high hτ hY32 (r2 := 2 * m) (by linarith)
  rw [heq, trectVal_eq_half, s.traysVal_two_mul, zero_add, norm_mul] at hpos
  rw [heq, trectVal_eq_half, s.traysVal_two_mul, zero_add, norm_mul] at hρ
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12] at hρ hpos
  linarith

private lemma Sector.junction_R_two_mul (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox)
    {m : ℕ} (hm : 1 ≤ m) {Y : ℝ} (hY : 3 / 2 < Y) :
    ThorLVal Y (s.g3P .F τ) (2 * m) + ThorRVal Y (s.g3P .F τ) (2 * m) +
      TupVal Y (s.kerP .F τ) (2 * m) = 0 := by
  have h := s.trect_three_halves_two_mul hτ hm
  rw [s.trect_three_halves_eq_high hτ hY (by positivity), trectVal_eq_half,
    s.traysVal_two_mul, zero_add] at h
  simpa using h

private lemma Sector.norm_tvertVal_le (s : Sector) {Y : ℝ} {φ : ℍ → ℂ} (hY : 0 < Y)
    (hint : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * ((0 : ℝ) : ℂ) / (u : ℂ)))
      (Set.Ioi Y⁻¹) volume) {r2 : ℝ} (hr2 : 0 ≤ r2) :
    ‖TvertVal s Y φ r2‖ ≤ ∫ u in Set.Ioi Y⁻¹,
      ‖((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * ((0 : ℝ) : ℂ) / (u : ℂ))‖ := by
  have hsign : ‖-s.sign * I‖ = 1 := by
    cases s <;> simp [Sector.sign]
  rw [TvertVal, norm_mul, hsign, one_mul]
  refine norm_integral_le_of_norm_le hint.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := (inv_pos.mpr hY).trans hu
  rw [norm_mul, norm_mul (((u : ℂ) ^ 4)⁻¹ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h0 : ‖cexp (-π * ((0 : ℝ) : ℂ) / (u : ℂ))‖ = 1 := by simp
  rw [h0, Complex.norm_exp]
  have : (-π * (r2 : ℂ) / (u : ℂ)).re = -π * r2 / u := by
    rw [show (-π * (r2 : ℂ) / (u : ℂ)) = ((-π * r2 / u : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [this, Real.exp_le_one_iff]
  have : 0 ≤ π * r2 / u := by positivity
  rw [neg_mul, neg_div]; linarith

/-- **Sample derivatives vanish.** The `3/2`-height rectangular operator of `Φ_s` has derivative
`0` in `r²` at `r² = 2m`, `m ≥ 1`, for a junction-box `τ`. -/
private lemma Sector.hasDerivAt_trect_three_halves_two_mul (s : Sector) {τ : ℍ}
    (hτ : (τ : ℂ) ∈ junctionBox) {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (fun r2 : ℝ => TrectVal s (3 / 2) (s.kerP .F τ) (s.g3P .F τ) r2) 0 (2 * m) := by
  obtain ⟨K, Y₁, hK, hY₁, hest⟩ := s.exists_junction_high_est hτ
  have hm1 : (2 : ℝ) ≤ 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨Y, hY, hY2, hρ⟩ := exists_rho_le hK (max Y₁ 2) hc
  have hYY₁ : Y₁ ≤ Y := le_trans (le_max_left _ _) hY
  have hY32 : 3 / 2 < Y := by linarith [le_trans (le_max_right _ _) hY]
  have hY0 : 0 < Y := by linarith
  have hint := s.integrableOn_vert_junction hτ hY32 (r2 := 0) le_rfl
  set V := ∫ u in Set.Ioi Y⁻¹, ‖((u : ℂ) ^ 4)⁻¹ * s.kerP .F τ (ofComplex (I * (u : ℂ))) *
    cexp (-π * ((0 : ℝ) : ℂ) / (u : ℂ))‖ with hV
  have hV0 : 0 ≤ V := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  set δ := min 1 (c / (π ^ 2 * (V + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds ((2 : ℝ) * m) hδ0] with r2 hr2
  rw [Metric.mem_ball, Real.dist_eq] at hr2
  have hh1 : |r2 - 2 * m| < 1 := hr2.trans_le (min_le_left _ _)
  have hh2 : |r2 - 2 * m| ≤ c / (π ^ 2 * (V + 1)) := hr2.le.trans (min_le_right _ _)
  have hr1 : 1 ≤ r2 := by rw [abs_lt] at hh1; linarith
  rw [s.trect_three_halves_two_mul hτ hm, sub_zero, smul_zero, sub_zero,
    s.trect_three_halves_eq_high hτ hY32 (by linarith), trectVal_eq_half, norm_mul,
    Real.norm_eq_abs]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  have hR := (hest Y hYY₁ r2 (2 * m) hr1 (by linarith)).1
  rw [s.junction_R_two_mul hτ hm hY32, sub_zero] at hR
  have hT : ‖TraysVal s Y (s.kerP .F τ) r2‖ ≤ c * |r2 - 2 * m| := by
    rw [TraysVal, norm_mul]
    have hf := norm_ray_factor_le m r2
    have hv := s.norm_tvertVal_le hY0 hint (by linarith : 0 ≤ r2)
    have hπ : 0 < π ^ 2 * (V + 1) := by positivity
    have hk : π ^ 2 * |r2 - 2 * m| * V ≤ c := by
      have := mul_le_mul_of_nonneg_left hh2 hπ.le
      rw [mul_div_cancel₀ _ hπ.ne'] at this
      nlinarith [abs_nonneg (r2 - 2 * m), sq_nonneg π]
    calc _ ≤ (π ^ 2 * (r2 - 2 * m) ^ 2) * V :=
          mul_le_mul hf hv (norm_nonneg _) (by positivity)
      _ = (π ^ 2 * |r2 - 2 * m| * V) * |r2 - 2 * m| := by
          rw [show (r2 - 2 * m) ^ 2 = |r2 - 2 * m| ^ 2 from (sq_abs _).symm]; ring
      _ ≤ c * |r2 - 2 * m| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  have hR' : ‖ThorLVal Y (s.g3P .F τ) r2 + ThorRVal Y (s.g3P .F τ) r2 +
      TupVal Y (s.kerP .F τ) r2‖ ≤ c * |r2 - 2 * m| :=
    hR.trans (mul_le_mul_of_nonneg_right hρ (abs_nonneg _))
  calc 1 / 2 * ‖_‖ ≤ 1 / 2 * (c * |r2 - 2 * m| + c * |r2 - 2 * m|) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hT hR')) (by norm_num)
    _ = c * |r2 - 2 * m| := by ring

end SampleZero

section SampleJunction

private lemma norm_realIncl_sq_eight (r : ℝ) : ‖(realIncl r : E8)‖ ^ 2 = r ^ 2 := by
  rw [norm_realIncl, sq_abs]

private lemma Sector.hiF_realIncl (s : Sector) {τ : ℂ} (him : 11 / 10 ≤ τ.im) (r : ℝ) :
    s.hiF τ (realIncl r : E8) =
      TrectVal s 1 (s.kerP .F (ofComplex τ)) (s.g3P .F (ofComplex τ)) (r ^ 2) := by
  rw [s.hiF_apply him, norm_realIncl_sq_eight]

private lemma cexp_sample_exponent (τ : ℂ) (m : ℕ) :
    cexp (π * I * τ * ((2 * m : ℝ) : ℂ)) = cexp (2 * π * I * (m : ℂ) * τ) := by
  congr 1; push_cast; ring

/-- **Sample values on the junction box.** -/
private lemma Sector.hiF_sample_junction (s : Sector) {τ : ℂ} (hτ : τ ∈ junctionBox) {m : ℕ}
    (hm : 1 ≤ m) :
    s.hiF τ (realIncl (Real.sqrt (2 * (m : ℝ))) : E8) = cexp (2 * π * I * (m : ℂ) * τ) := by
  have him : 11 / 10 ≤ τ.im := hτ.2.2.1.le
  have h0 : 0 < τ.im := by linarith
  have hc : ((ofComplex τ : ℍ) : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]
  have hτ' : ((ofComplex τ : ℍ) : ℂ) ∈ junctionBox := by rw [hc]; exact hτ
  rw [s.hiF_realIncl him, Real.sq_sqrt (by positivity)]
  have h1 := s.trect_one_sub_three_halves hτ' (r2 := 2 * m) (by positivity)
  rw [s.trect_three_halves_two_mul hτ' hm, sub_zero, hc] at h1
  rw [h1, cexp_sample_exponent]

/-- **Sample derivatives on the junction box.** -/
private lemma Sector.hasDerivAt_hiF_sample_junction (s : Sector) {τ : ℂ} (hτ : τ ∈ junctionBox)
    {m : ℕ} (hm : 1 ≤ m) :
    HasDerivAt (fun r : ℝ => s.hiF τ (realIncl r : E8))
      (2 * π * I * τ * (Real.sqrt (2 * (m : ℝ)) : ℂ) * cexp (2 * π * I * (m : ℂ) * τ))
      (Real.sqrt (2 * (m : ℝ))) := by
  have him : 11 / 10 ≤ τ.im := hτ.2.2.1.le
  have h0 : 0 < τ.im := by linarith
  have hc : ((ofComplex τ : ℍ) : ℂ) = τ := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]
  have hτ' : ((ofComplex τ : ℍ) : ℂ) ∈ junctionBox := by rw [hc]; exact hτ
  have hm0 : (0 : ℝ) < 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set G : ℝ → ℂ := fun r2 =>
    TrectVal s 1 (s.kerP .F (ofComplex τ)) (s.g3P .F (ofComplex τ)) r2 with hG
  have h1 := s.hasDerivAt_trect_three_halves_two_mul hτ' hm
  have h2 : HasDerivAt (fun r2 : ℝ => cexp (π * I * τ * (r2 : ℂ)))
      (cexp (π * I * τ * ((2 * m : ℝ) : ℂ)) * (π * I * τ)) (2 * m) := by
    have := ((hasDerivAt_id ((2 : ℝ) * m)).ofReal_comp.const_mul ((π : ℂ) * I * τ)).cexp
    simpa using this
  have hGd : HasDerivAt G (0 + cexp (π * I * τ * ((2 * m : ℝ) : ℂ)) * (π * I * τ)) (2 * m) := by
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hm0] with r2 hr2
    have := s.trect_one_sub_three_halves hτ' (r2 := r2) hr2.le
    rw [hc] at this
    simp only [hG, Pi.add_apply]
    linear_combination this
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * Real.sqrt (2 * (m : ℝ)))
      (Real.sqrt (2 * (m : ℝ))) := by
    simpa using hasDerivAt_pow 2 (Real.sqrt (2 * (m : ℝ)))
  have hGd' : HasDerivAt G (0 + cexp (π * I * τ * ((2 * m : ℝ) : ℂ)) * (π * I * τ))
      (Real.sqrt (2 * (m : ℝ)) ^ 2) := by
    rw [Real.sq_sqrt hm0.le]; exact hGd
  have hcomp := HasDerivAt.scomp (h := fun r : ℝ => r ^ 2) (Real.sqrt (2 * (m : ℝ))) hGd' hsq
  have hfun : (fun r : ℝ => s.hiF τ (realIncl r : E8)) = G ∘ fun r : ℝ => r ^ 2 := by
    funext r; simp only [Function.comp, hG]; exact s.hiF_realIncl him r
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [Complex.real_smul, cexp_sample_exponent]
  push_cast; ring

end SampleJunction

section SampleGlobal

private lemma hasDerivAt_schwartz_realIncl (F : 𝓢(E8, ℂ)) (r : ℝ) :
    HasDerivAt (fun t : ℝ => F (realIncl t : E8))
      (iteratedFDeriv ℝ 1 F (realIncl r : E8) (fun _ => (realIncl 1 : E8))) r := by
  rw [iteratedFDeriv_one_apply]
  exact (F.differentiableAt.hasFDerivAt).comp_hasDerivAt r (hasDerivAt_realIncl r)

/-- Rectangles `(-A, A) × (11/10, B)` exhausting `{Im > 11/10}` contain the junction box. -/
private lemma eqOn_hi_of_junction {f g : ℂ → ℂ} {τ : ℂ} (him : 11 / 10 < τ.im)
    (hf : ∀ w : ℂ, 11 / 10 < w.im → DifferentiableAt ℂ f w)
    (hg : ∀ w : ℂ, 11 / 10 < w.im → DifferentiableAt ℂ g w)
    (heq : ∀ w ∈ junctionBox, f w = g w) : f τ = g τ := by
  set A := |τ.re| + 1
  set B := τ.im + 1
  have hA : 1 ≤ A := by simp only [A]; linarith [abs_nonneg τ.re]
  have key := eqOn_of_differentiableOn_reProdIm (a := -A) (b := A) (y₁ := 11 / 10)
    (y₂ := B) (a' := 1 / 10) (b' := 2 / 5) (y₁' := 11 / 10) (y₂' := 7 / 5)
    (by linarith) (by linarith) le_rfl (by simp only [B]; linarith) (by norm_num) (by norm_num)
    (f := f) (g := g)
    (fun w hw => (hf w hw.2.1).differentiableWithinAt)
    (fun w hw => (hg w hw.2.1).differentiableWithinAt)
    (fun w hw => heq w ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩)
  exact key ⟨⟨by linarith [neg_abs_le τ.re], by linarith [le_abs_self τ.re]⟩,
    ⟨him, by simp only [B]; linarith⟩⟩

/-- **Sample values** of the `hi` family: `F(τ)(√(2m)) = e^{2πimτ}` for `Im τ > 11/10`,
`m ≥ 1`. -/
private lemma Sector.hiF_sample_eval (s : Sector) {τ : ℂ} (him : 11 / 10 < τ.im) {m : ℕ}
    (hm : 1 ≤ m) :
    s.hiF τ (realIncl (Real.sqrt (2 * (m : ℝ))) : E8) = cexp (2 * π * I * (m : ℂ) * τ) := by
  refine eqOn_hi_of_junction (f := fun w => s.hiF w (realIncl (Real.sqrt (2 * (m : ℝ)))))
    (g := fun w => cexp (2 * π * I * (m : ℂ) * w)) him (fun w hw => ?_) (fun w _ => by fun_prop)
    (fun w hw => s.hiF_sample_junction hw hm)
  simpa only [iteratedFDeriv_zero_apply] using s.differentiableAt_hiF hw 0
    (realIncl (Real.sqrt (2 * (m : ℝ)))) (fun _ => 0)

/-- **Sample derivatives** of the `hi` family: the radial derivative of `F(τ)` at `√(2m)` is
`2πiτ√(2m) e^{2πimτ}` for `Im τ > 11/10`, `m ≥ 1`. -/
private lemma Sector.hiF_sample_deriv (s : Sector) {τ : ℂ} (him : 11 / 10 < τ.im) {m : ℕ}
    (hm : 1 ≤ m) :
    deriv ((s.hiF τ : E8 → ℂ) ∘ realIncl) (Real.sqrt (2 * (m : ℝ))) =
      2 * π * I * τ * (Real.sqrt (2 * (m : ℝ)) : ℂ) * cexp (2 * π * I * (m : ℂ) * τ) := by
  have hd : ∀ w : ℂ, deriv ((s.hiF w : E8 → ℂ) ∘ realIncl) (Real.sqrt (2 * (m : ℝ))) =
      iteratedFDeriv ℝ 1 (s.hiF w) (realIncl (Real.sqrt (2 * (m : ℝ))) : E8)
        (fun _ => (realIncl 1 : E8)) :=
    fun w => (hasDerivAt_schwartz_realIncl (s.hiF w) _).deriv
  rw [hd]
  refine eqOn_hi_of_junction
    (f := fun w => iteratedFDeriv ℝ 1 (s.hiF w) (realIncl (Real.sqrt (2 * (m : ℝ))) : E8)
      (fun _ => (realIncl 1 : E8)))
    (g := fun w => 2 * π * I * w * (Real.sqrt (2 * (m : ℝ)) : ℂ) * cexp (2 * π * I * (m : ℂ) * w))
    him (fun w hw => s.differentiableAt_hiF hw 1 _ _) (fun w _ => by fun_prop) (fun w hw => ?_)
  rw [← hd]
  exact (s.hasDerivAt_hiF_sample_junction hw hm).deriv

/-- **Sample values** of the global family `F(τ)` for `Im τ > 11/10`, `m ≥ 1`. -/
private lemma Sector.globF_sample_eval (s : Sector) {τ : ℂ} (him : 11 / 10 < τ.im) {m : ℕ}
    (hm : 1 ≤ m) :
    s.globF τ (realIncl (Real.sqrt (2 * (m : ℝ))) : E8) = cexp (2 * π * I * (m : ℂ) * τ) := by
  rw [s.globF_eq_hiF him]; exact s.hiF_sample_eval him hm

/-- **Sample derivatives** of the global family `F(τ)` for `Im τ > 11/10`, `m ≥ 1`. -/
private lemma Sector.globF_sample_deriv (s : Sector) {τ : ℂ} (him : 11 / 10 < τ.im) {m : ℕ}
    (hm : 1 ≤ m) :
    deriv ((s.globF τ : E8 → ℂ) ∘ realIncl) (Real.sqrt (2 * (m : ℝ))) =
      2 * π * I * τ * (Real.sqrt (2 * (m : ℝ)) : ℂ) * cexp (2 * π * I * (m : ℂ) * τ) := by
  rw [s.globF_eq_hiF him]; exact s.hiF_sample_deriv him hm

end SampleGlobal

/-! ### Section 5A: the `S`-law of `F_s` on `Ω_S`

For `Im τ > 7/10` and `Im (S • τ) > 7/10`, `τ⁻⁴ F_s(S • τ) = -s F_s(τ) + E_s(τ)` with
`E_s(τ) = s e(τ) + τ⁻⁴ e(S • τ)`. Near `i` both `τ` and `S • τ` lie in the near-axis `lo` box, where
`F_s = T_{3/2}(Φ_s) + e` and `Φ_s(S • τ, ·) = -s τ⁴ Φ_s(τ, ·)`; the identity theorem carries the
law to all of `Ω_S = {Im τ > 7/10} ∩ B(5i/7, 5/7)`. -/

section SLaw

private lemma TrectDetourVertVal_const_mul (s : Sector) (Y Ytop : ℝ) (c : ℂ) (φ g3 : ℍ → ℂ)
    (r2 : ℝ) :
    TrectDetourVertVal s Y Ytop (fun z => c * φ z) (fun z => c * g3 z) r2 =
      c * TrectDetourVertVal s Y Ytop φ g3 r2 := by
  simp only [TrectDetourVertVal, TvertDetourVal, ThorLVal, ThorRVal, TupVal, mul_assoc,
    mul_left_comm _ c, intervalIntegral.integral_const_mul, integral_const_mul]
  ring

private lemma Sector.kerP_F_S_smul (s : Sector) (τ : ℍ) :
    s.kerP .F (ModularGroup.S • τ) = fun z => (-s.sign * (τ : ℂ) ^ 4) * s.kerP .F τ z :=
  funext fun z => s.phi_tau_S_smul τ z

private lemma Sector.g3P_F_S_smul (s : Sector) (τ : ℍ) :
    s.g3P .F (ModularGroup.S • τ) = fun z => (-s.sign * (τ : ℂ) ^ 4) * s.g3P .F τ z :=
  funext fun z => s.g3_tau_S_smul τ z

private lemma neg_inv_re_im (w : ℂ) :
    (-w⁻¹).re = -w.re / (w.re ^ 2 + w.im ^ 2) ∧ (-w⁻¹).im = w.im / (w.re ^ 2 + w.im ^ 2) := by
  simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, sq, neg_div]

private lemma ofComplex_neg_inv {w : ℂ} (hw : 0 < w.im) :
    ofComplex (-w⁻¹) = ModularGroup.S • ofComplex w := by
  rw [S_ofComplex_eq' hw, inv_neg]

private lemma coe_ofComplex {w : ℂ} (hw : 0 < w.im) : ((ofComplex w : ℍ) : ℂ) = w := by
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]

private lemma neg_inv_bounds {w : ℂ}
    (hw : w ∈ Set.Ioo (-1 / 30 : ℝ) (1 / 30) ×ℂ Set.Ioo (29 / 30 : ℝ) (31 / 30)) :
    |(-w⁻¹).re| ≤ 2 / 25 ∧ 7 / 10 < (-w⁻¹).im ∧ (-w⁻¹).im < 7 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
  obtain ⟨hr, hi⟩ := neg_inv_re_im w
  have hden : 0 < w.re ^ 2 + w.im ^ 2 := by nlinarith [sq_nonneg w.re]
  have hx : |w.re| < 1 / 30 := abs_lt.mpr ⟨by linarith, h2⟩
  have hx2 : w.re ^ 2 < 1 / 900 := by nlinarith [sq_abs w.re, abs_nonneg w.re]
  have hy2 : (29 / 30 : ℝ) ^ 2 < w.im ^ 2 := by nlinarith
  have hy2' : w.im ^ 2 < (31 / 30 : ℝ) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, abs_div, abs_neg, abs_of_pos hden, div_le_iff₀ hden]
    nlinarith [sq_nonneg w.re]
  · rw [hi, lt_div_iff₀ hden]; nlinarith [sq_nonneg w.re]
  · rw [hi, div_lt_iff₀ hden]; nlinarith [sq_nonneg w.re]

private lemma Sector.globF_eq_loFG_near (s : Sector) {w : ℂ} (hre : |w.re| ≤ 2 / 25)
    (him1 : 7 / 10 < w.im) (him2 : w.im < 7 / 5) : s.globF w = s.loFG w := by
  have h := s.globF_eq_loFG_sub him1 him2 0 (by simpa using hre.trans_lt (by norm_num))
  simpa using h

/-- The pointwise `S`-law on the box `|Re w| < 1/30, 29/30 < Im w < 31/30` around `i`. -/
private lemma Sector.sLaw_box (s : Sector) {w : ℂ}
    (hw : w ∈ Set.Ioo (-1 / 30 : ℝ) (1 / 30) ×ℂ Set.Ioo (29 / 30 : ℝ) (31 / 30)) (x : E8) :
    (w ^ 4)⁻¹ * s.globF (-w⁻¹) x = -s.sign * s.globF w x +
      (s.sign * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
  have hw0 : 0 < w.im := by linarith
  have hre : |w.re| ≤ 2 / 25 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hr', hi1', hi2'⟩ := neg_inv_bounds hw
  have hw' : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw0; exact lt_irrefl 0 hw0
  rw [s.globF_eq_loFG_near hre (by linarith) (by linarith),
    s.globF_eq_loFG_near hr' hi1' hi2']
  simp only [Sector.loFG, add_apply, gaussianComplexSchwartz_apply]
  rw [s.loF_apply_near hre (by linarith) (by linarith), s.loF_apply_near hr' hi1'.le hi2'.le,
    coe_ofComplex hw0, coe_ofComplex (by linarith : 0 < (-w⁻¹).im), ofComplex_neg_inv hw0,
    s.kerP_F_S_smul, s.g3P_F_S_smul, TrectDetourVertVal_const_mul, coe_ofComplex hw0]
  field_simp
  ring

/-- `Ω_S = {Im τ > 7/10} ∩ B(5i/7, 5/7)`: the points with `Im τ > 7/10` and `Im (S • τ) > 7/10`. -/
private def omegaS : Set ℂ := {w | 7 / 10 < w.im} ∩ Metric.ball ((5 / 7 : ℂ) * I) (5 / 7)

private lemma mem_omegaS {w : ℂ} : w ∈ omegaS ↔ 7 / 10 < w.im ∧ 7 / 10 < (-w⁻¹).im := by
  have key : ‖w - (5 / 7 : ℂ) * I‖ ^ 2 = w.re ^ 2 + w.im ^ 2 - 10 / 7 * w.im + 25 / 49 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  obtain ⟨_, hi⟩ := neg_inv_re_im w
  simp only [omegaS, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  refine and_congr_right fun h1 => ?_
  have hden : 0 < w.re ^ 2 + w.im ^ 2 := by nlinarith [sq_nonneg w.re]
  rw [hi, lt_div_iff₀ hden]
  constructor
  · intro h2
    have h2' : ‖w - (5 / 7 : ℂ) * I‖ ^ 2 < (5 / 7) ^ 2 :=
      pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
    rw [key] at h2'; nlinarith
  · intro h2
    have h2' : ‖w - (5 / 7 : ℂ) * I‖ ^ 2 < (5 / 7) ^ 2 := by rw [key]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2'

/-- The pointwise `S`-law on all of `Ω_S` (identity theorem from `sLaw_box`). -/
private lemma Sector.sLaw_pt (s : Sector) {w : ℂ} (hw : w ∈ omegaS) (x : E8) :
    (w ^ 4)⁻¹ * s.globF (-w⁻¹) x = -s.sign * s.globF w x +
      (s.sign * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
  have hopen : IsOpen omegaS :=
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  have hconn : IsPreconnected omegaS :=
    ((convex_halfSpace_im_gt _).inter (convex_ball _ _)).isPreconnected
  have hne : ∀ w ∈ omegaS, w ≠ 0 := fun w hw h => by
    have := hw.1; rw [Set.mem_ofPred_eq, h, Complex.zero_im] at this; linarith
  have hev0 : ∀ {G : ℂ → 𝓢(E8, ℂ)} {w : ℂ}, SchwartzHoloAt G w →
      DifferentiableAt ℂ (fun w => G w x) w := fun h => by
    simpa only [iteratedFDeriv_zero_apply] using h 0 x (fun _ => 0)
  have hf : DifferentiableOn ℂ (fun w => (w ^ 4)⁻¹ * s.globF (-w⁻¹) x) omegaS := by
    intro w hw
    have hw0 := hne w hw
    have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have hS := (mem_omegaS.mp hw).2
    have hinv : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) w := by fun_prop (disch := assumption)
    have h1 : DifferentiableAt ℂ (fun w => s.globF (-w⁻¹) x) w :=
      DifferentiableAt.comp (g := fun z => s.globF z x) w (hev0 (s.schwartzHoloAt_globF hS)) hinv
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 4)⁻¹) w := by fun_prop (disch := assumption)
    exact (h2.mul h1).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w => -s.sign * s.globF w x +
      (s.sign * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) omegaS := by
    intro w hw
    have hw0 := hne w hw
    have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have h1 : DifferentiableAt ℂ (fun w => s.globF w x) w := hev0 (s.schwartzHoloAt_globF hw.1)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => s.sign * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ))) w := by
      fun_prop (disch := assumption)
    exact (((differentiableAt_const _).mul h1).add h2).differentiableWithinAt
  have hI : I ∈ omegaS := mem_omegaS.mpr ⟨by simp; norm_num, by simp; norm_num⟩
  have hev : (fun w => (w ^ 4)⁻¹ * s.globF (-w⁻¹) x) =ᶠ[𝓝 I] (fun w => -s.sign * s.globF w x +
      (s.sign * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) := by
    have hbox : Set.Ioo (-1 / 30 : ℝ) (1 / 30) ×ℂ Set.Ioo (29 / 30 : ℝ) (31 / 30) ∈ 𝓝 I :=
      (isOpen_box _ _ _ _).mem_nhds (mem_box.mpr ⟨by norm_num, by norm_num, by norm_num,
        by norm_num⟩)
    filter_upwards [hbox] with w hw using s.sLaw_box hw x
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hopen)
    hconn hI hev hw

/-- The `S`-inhomogeneity `E_s(τ) = s e(τ) + τ⁻⁴ e(S • τ)` of `F_s`. -/
private def Sector.sErr (s : Sector) (τ : ℍ) : 𝓢(E8, ℂ) :=
  s.sign • gaussianComplexSchwartz τ +
    ((τ : ℂ) ^ 4)⁻¹ • gaussianComplexSchwartz (ModularGroup.S • τ)

private lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]; simp

/-- **The `S`-law of `F_s` on `Ω_S`:** `τ⁻⁴ F_s(S • τ) = -s F_s(τ) + E_s(τ)`. -/
private lemma Sector.globF_S (s : Sector) {τ : ℍ} (h1 : 7 / 10 < τ.im)
    (h2 : 7 / 10 < (ModularGroup.S • τ).im) :
    ((τ : ℂ) ^ 4)⁻¹ • s.globF ((ModularGroup.S • τ : ℍ) : ℂ) =
      (-s.sign) • s.globF τ + s.sErr τ := by
  have hw : (τ : ℂ) ∈ omegaS :=
    mem_omegaS.mpr ⟨h1, by rw [← coe_S_smul]; exact h2⟩
  ext x
  have h := s.sLaw_pt hw x
  simp only [Sector.sErr, smul_apply, add_apply, smul_eq_mul, gaussianComplexSchwartz_apply,
    coe_S_smul] at h ⊢
  exact h

end SLaw

end

/-! ### Section 5A: Fourier eigenfunction identity (PART A1) -/

section FourierHi

private lemma fourier_gaussian_E8c {z : ℂ} (hz : 0 < z.im) (ξ : E8) :
    𝓕 (fun x : E8 => cexp (π * I * z * (‖x‖ ^ 2 : ℂ))) ξ =
      (z ^ 4)⁻¹ * cexp (π * I * (-1 / z) * (‖ξ‖ ^ 2 : ℂ)) := by
  have hb : 0 < (-((π : ℂ) * I * z)).re := by
    have : (-((π : ℂ) * I * z)).re = π * z.im := by
      rw [show -((π : ℂ) * I * z) = ((π : ℝ) : ℂ) * (-I * z) by ring,
        Complex.re_ofReal_mul]
      simp
    rw [this]
    exact mul_pos Real.pi_pos hz
  have h := fourier_gaussian_innerProductSpace (V := E8) hb ξ
  have hfin : Module.finrank ℝ E8 = 8 := by simp [E8]
  rw [hfin] at h
  have hfn : (fun v : E8 => cexp (-(-((π : ℂ) * I * z)) * (‖v‖ : ℂ) ^ 2)) =
      fun x : E8 => cexp (π * I * z * (‖x‖ ^ 2 : ℂ)) := by
    ext x; congr 1; ring
  rw [hfn] at h
  rw [h]
  have hzne : z ≠ 0 := by intro h0; simp [h0] at hz
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv : (π : ℂ) / -((π : ℂ) * I * z) = I / z := by
    field_simp
    ring_nf
    simp
  have hpow : ((π : ℂ) / -((π : ℂ) * I * z)) ^ (((8 : ℕ) : ℂ) / 2) = (z ^ 4)⁻¹ := by
    rw [hdiv, show ((8 : ℕ) : ℂ) / 2 = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, div_pow,
      Complex.I_pow_four, one_div]
  have hexp : -(π : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / -((π : ℂ) * I * z) =
      π * I * (-1 / z) * (‖ξ‖ ^ 2 : ℂ) := by
    field_simp
    ring_nf
    simp
  rw [hpow, hexp]

private lemma fourier_gaussianIntegral_E8c
    {s : Set ℝ} (hs : MeasurableSet s)
    {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (hint : IntegrableOn (fun t => ‖h t‖ * ((γ t).im ^ 4)⁻¹) s volume) (ξ : E8) :
    𝓕 (fun x : E8 => ∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) ξ =
      ∫ t in s, h t * (γ t ^ 4)⁻¹ * cexp (π * I * (-1 / γ t) * (‖ξ‖ ^ 2 : ℂ)) := by
  rw [Real.fourier_eq]
  let K : E8 → ℝ → ℂ := fun x t =>
    Real.fourierChar (-(inner ℝ x ξ)) • (h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)))
  have hsmul : ∀ x : E8,
      Real.fourierChar (-(inner ℝ x ξ)) • (∫ t in s, h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) =
        ∫ t in s, K x t := fun x => by
    simp only [K, Circle.smul_def, smul_eq_mul]
    exact (integral_const_mul _ _).symm
  simp_rw [hsmul]
  have hK_norm : ∀ x : E8, ∀ t : ℝ,
      ‖K x t‖ = ‖h t‖ * Real.exp (-π * (γ t).im * ‖x‖ ^ 2) := by
    intro x t
    simp only [K, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_exp]
    congr 2
    have : (π * I * γ t * (‖x‖ ^ 2 : ℂ)) = ((π * ‖x‖ ^ 2 : ℝ) : ℂ) * (I * γ t) := by
      push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod (volume.restrict s)) := by
    have h1 : AEStronglyMeasurable (fun p : E8 × ℝ =>
        (Real.fourierChar (-(inner ℝ p.1 ξ)) : ℂ)) (volume.prod (volume.restrict s)) :=
      (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : E8 × ℝ => h p.2) (volume.prod (volume.restrict s)) :=
      hh_meas.comp_snd
    have h3 : AEStronglyMeasurable (fun p : E8 × ℝ =>
        cexp (π * I * γ p.2 * (‖p.1‖ ^ 2 : ℂ))) (volume.prod (volume.restrict s)) := by
      have hg : AEStronglyMeasurable (fun p : E8 × ℝ => γ p.2)
          (volume.prod (volume.restrict s)) := hγ_meas.comp_snd
      have hx : AEStronglyMeasurable (fun p : E8 × ℝ => (‖p.1‖ ^ 2 : ℂ))
          (volume.prod (volume.restrict s)) :=
        ((Complex.continuous_ofReal.comp (continuous_norm.comp continuous_fst)).pow
          2).aestronglyMeasurable
      exact Complex.continuous_exp.comp_aestronglyMeasurable ((hg.const_mul (π * I)).mul hx)
    change AEStronglyMeasurable (fun p : E8 × ℝ =>
      (Real.fourierChar (-(inner ℝ p.1 ξ)) : ℂ) *
        (h p.2 * cexp (π * I * γ p.2 * (‖p.1‖ ^ 2 : ℂ)))) (volume.prod (volume.restrict s))
    exact h1.mul (h2.mul h3)
  have hjoint : Integrable (Function.uncurry K) (volume.prod (volume.restrict s)) := by
    rw [integrable_prod_iff' hK_meas]
    constructor
    · filter_upwards [ae_restrict_mem hs] with t ht
      have hre : 0 < π * (γ t).im := mul_pos Real.pi_pos (hγ_im t ht)
      have hint_g :
          Integrable (fun x : E8 => ‖h t‖ * Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) volume := by
        have hgauss := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E8)
          (b := ((π * (γ t).im : ℝ) : ℂ)) (by simpa using hre) 0 0
        have hgn : Integrable (fun x : E8 => Real.exp (-(π * (γ t).im) * ‖x‖ ^ 2)) volume := by
          refine hgauss.norm.congr (Filter.Eventually.of_forall fun x => ?_)
          simp only [zero_mul, add_zero, Complex.norm_exp]
          congr 1
          have : (-((π * (γ t).im : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) =
              ((-(π * (γ t).im) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        exact hgn.const_mul ‖h t‖
      refine hint_g.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · change AEStronglyMeasurable (fun x : E8 =>
          (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) *
            (h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ)))) volume
        have hc1 : Continuous (fun x : E8 => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
        have hc2 : Continuous (fun x : E8 => h t * cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)))
        exact (hc1.mul hc2).aestronglyMeasurable
      · simp only [Function.uncurry, hK_norm, neg_mul]; exact le_rfl
    · refine hint.congr ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      have hre : 0 < π * (γ t).im := mul_pos Real.pi_pos (hγ_im t ht)
      have hfin : Module.finrank ℝ E8 = 8 := by simp [E8]
      have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E8) hre
      rw [hfin] at hgauss
      have heval : ∫ x : E8, ‖K x t‖ = ‖h t‖ * ((γ t).im ^ 4)⁻¹ := by
        simp_rw [hK_norm, show ∀ x : E8, -π * (γ t).im * ‖x‖ ^ 2 = -(π * (γ t).im) * ‖x‖ ^ 2 by
          intro x; ring]
        rw [integral_const_mul, hgauss]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have him : (γ t).im ≠ 0 := (hγ_im t ht).ne'
        rw [show ((8 : ℕ) : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 1
        field_simp
      exact heval.symm
  rw [integral_integral_swap hjoint]
  refine setIntegral_congr_fun hs fun t ht => ?_
  have h1 : (∫ x : E8, K x t) = h t * 𝓕 (fun x : E8 => cexp (π * I * γ t * (‖x‖ ^ 2 : ℂ))) ξ := by
    rw [Real.fourier_eq, ← integral_const_mul]
    congr 1; ext x
    simp only [K, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, fourier_gaussian_E8c (hγ_im t ht) ξ]
  ring

/-- FTC along a `C¹` path for a function with a primitive. -/
private lemma integral_comp_mul_deriv_eq_sub {U : Set ℂ} {G k : ℂ → ℂ}
    (hG : ∀ z ∈ U, HasDerivAt G (k z) z) (hk : ContinuousOn k U)
    {p p' : ℝ → ℂ} {a b : ℝ} (hp : ∀ t ∈ Set.uIcc a b, HasDerivAt p (p' t) t)
    (hp' : ContinuousOn p' (Set.uIcc a b)) (hpU : ∀ t ∈ Set.uIcc a b, p t ∈ U) :
    ∫ t in a..b, k (p t) * p' t = G (p b) - G (p a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G ∘ p)
    (fun t ht => (hG _ (hpU t ht)).comp t (hp t ht)) ?_
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ hp')
  exact hk.comp (fun t ht => (hp t ht).continuousAt.continuousWithinAt) fun t ht => hpU t ht

/-- The half-strip on which the Fourier contour deformation takes place. -/
private def fourierStrip : Set ℂ := Set.Ioo (-11 / 10 : ℝ) (11 / 10) ×ℂ Set.Ioi (2 / 5 : ℝ)

private lemma mem_fourierStrip {z : ℂ} :
    z ∈ fourierStrip ↔ -11 / 10 < z.re ∧ z.re < 11 / 10 ∧ 2 / 5 < z.im := by
  simp only [fourierStrip, Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioi, and_assoc]

/-- Two vertical rays `Re = 0`, `Re = σ` (`|σ| ≤ 1`) from height `1`: the difference of the ray
integrals of `k` is the increment of a primitive `G` of `k` on `fourierStrip`, provided the
horizontal integrals at height `T` vanish as `T → ∞`. -/
private lemma ray_pair_eq {σ : ℝ} (hσ : |σ| ≤ 1) {G k : ℂ → ℂ}
    (hG : ∀ z ∈ fourierStrip, HasDerivAt G (k z) z) (hk : ContinuousOn k fourierStrip)
    (h0 : IntegrableOn (fun u : ℝ => k (I * u)) (Set.Ioi 1))
    (h1 : IntegrableOn (fun u : ℝ => k (σ + I * u)) (Set.Ioi 1))
    (hdec : Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..σ, k (x + I * T)) atTop (𝓝 0)) :
    I * ∫ u in Set.Ioi (1 : ℝ), (k (I * u) - k (σ + I * u)) = G (σ + I) - G I := by
  have hmem : ∀ c x : ℝ, |c| ≤ 1 → 1 ≤ x → (c : ℂ) + I * x ∈ fourierStrip := by
    intro c x hc hx
    rw [mem_fourierStrip]
    have := abs_le.mp hc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hV : ∀ c : ℝ, |c| ≤ 1 → ∀ T : ℝ, 1 ≤ T →
      I * ∫ u in (1 : ℝ)..T, k (c + I * u) = G (c + I * T) - G (c + I) := by
    intro c hc T hT
    have h := integral_comp_mul_deriv_eq_sub hG hk (p := fun u : ℝ => (c : ℂ) + I * u)
      (p' := fun _ => I) (a := 1) (b := T)
      (fun t _ => by
        simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul I).const_add (c : ℂ))
      continuousOn_const (fun t ht => hmem c t hc (by
        rw [Set.uIcc_of_le hT] at ht; exact ht.1))
    rw [← intervalIntegral.integral_const_mul]
    simpa [mul_comm] using h
  have hH : ∀ T : ℝ, 1 ≤ T →
      ∫ x in (0 : ℝ)..σ, k (x + I * T) = G (σ + I * T) - G (I * T) := by
    intro T hT
    have h := integral_comp_mul_deriv_eq_sub hG hk (p := fun x : ℝ => (x : ℂ) + I * T)
      (p' := fun _ => 1) (a := 0) (b := σ)
      (fun t _ => by simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp).add_const (I * (T : ℂ)))
      continuousOn_const (fun t ht => by
        have : |t| ≤ 1 := by
          rcases le_total 0 σ with h | h
          · rw [Set.uIcc_of_le h] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2,
              (abs_le.mp hσ).2]
          · rw [Set.uIcc_of_ge h] at ht; rw [abs_le]; constructor <;> linarith [ht.1, ht.2,
              (abs_le.mp hσ).1]
        have hm := hmem t T this hT
        simpa [mul_comm] using hm)
    simpa using h
  have hlim₁ : Tendsto (fun T : ℝ => I * ((∫ u in (1 : ℝ)..T, k (I * u)) -
      ∫ u in (1 : ℝ)..T, k (σ + I * u))) atTop
      (𝓝 (I * ((∫ u in Set.Ioi (1 : ℝ), k (I * u)) - ∫ u in Set.Ioi (1 : ℝ), k (σ + I * u)))) := by
    refine tendsto_const_nhds.mul (Tendsto.sub ?_ ?_)
    · exact intervalIntegral_tendsto_integral_Ioi 1 h0 tendsto_id
    · exact intervalIntegral_tendsto_integral_Ioi 1 h1 tendsto_id
  have hlim₂ : Tendsto (fun T : ℝ => I * ((∫ u in (1 : ℝ)..T, k (I * u)) -
      ∫ u in (1 : ℝ)..T, k (σ + I * u))) atTop (𝓝 (G (σ + I) - G I - 0)) := by
    refine (tendsto_const_nhds.sub hdec).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT
    have e0 := hV 0 (by simp) T hT
    have e1 := hV σ hσ T hT
    simp only [Complex.ofReal_zero, zero_add] at e0
    rw [mul_sub, e0, e1, hH T hT]
    ring
  have := tendsto_nhds_unique hlim₁ hlim₂
  rw [integral_sub h0 h1, this, sub_zero]


private lemma fourier_gaussianIntegral {s : Set ℝ} (hs : MeasurableSet s) {h γ : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s))
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict s))
    (hγ_im : ∀ t ∈ s, 0 < (γ t).im)
    (hint : IntegrableOn (fun t => ‖h t‖ * ((γ t).im ^ 4)⁻¹) s volume) (ξ : E8) :
    𝓕 (fun x : E8 => ∫ t in s, h t * cexp (π * I * γ t * ((‖x‖ ^ 2 : ℝ) : ℂ))) ξ =
      ∫ t in s, h t * (γ t ^ 4)⁻¹ * cexp (π * I * (-1 / γ t) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have e : ∀ y : E8, (((‖y‖ ^ 2 : ℝ)) : ℂ) = ((‖y‖ : ℂ) ^ 2) := fun y => by push_cast; ring
  simp only [e]
  exact fourier_gaussianIntegral_E8c hs hh_meas hγ_meas hγ_im hint ξ

/-- For `Im τ > 3`, every orbit point of `τ` with imaginary part `> 1/3` is an integer
translate of `τ`. -/
private lemma orbit_eq_vadd_of_three {τ : ℍ} (hτ : 3 < τ.im) (γ : SL(2, ℤ))
    (hw : 1 / 3 < (γ • τ).im) : ∃ m : ℤ, γ • τ = (m : ℝ) +ᵥ τ := by
  obtain ⟨hDpos, _, him⟩ := sl2z_re_im_eq γ τ
  by_cases hc : γ 1 0 = 0
  · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have hd := γ.2; rw [Matrix.det_fin_two] at hd; exact hd
    rw [hc, mul_zero, sub_zero] at hdet
    have hd_cases : (γ 0 0 = 1 ∧ γ 1 1 = 1) ∨ (γ 0 0 = -1 ∧ γ 1 1 = -1) :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
    refine ⟨γ 0 1 * γ 1 1, ?_⟩
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd]
    rcases hd_cases with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> simp [ha, hd, hc] <;> ring
  · exfalso
    rw [him] at hw
    have hc2 : (1 : ℝ) ≤ ((γ 1 0 : ℤ) : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ (γ 1 0) ^ 2 := by nlinarith [Int.one_le_abs hc, sq_abs (γ 1 0)]
      exact_mod_cast h1
    have hDge : τ.im ^ 2 ≤
        ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2 := by
      nlinarith [sq_nonneg ((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)), sq_pos_of_pos τ.im_pos]
    have hle : τ.im / (((γ 1 0 : ℤ) * τ.re + (γ 1 1 : ℤ)) ^ 2 + ((γ 1 0 : ℤ) * τ.im) ^ 2) ≤
        1 / τ.im := by
      rw [div_le_div_iff₀ hDpos τ.im_pos]; nlinarith
    have hinv : 1 / τ.im < 1 / 3 := by
      rw [div_lt_div_iff₀ τ.im_pos (by norm_num)]; linarith
    linarith

/-- For `Im τ > 3`, a point with `Im z > 1/3` and `Im z ≠ Im τ` is off the orbit of `τ`. -/
private lemma orbit_disjoint_of_three {τ : ℍ} (hτ : 3 < τ.im) {z : ℍ} (hz : 1 / 3 < z.im)
    (hne : z.im ≠ τ.im) (γ : SL(2, ℤ)) : z ≠ γ • τ := by
  rintro rfl
  obtain ⟨m, hm⟩ := orbit_eq_vadd_of_three hτ γ hz
  exact hne (by rw [hm]; simp)

private lemma Sector.kerP_z_vadd_one (s : Sector) (p : Part) (τ z : ℍ) :
    s.kerP p τ ((1 : ℝ) +ᵥ z) = s.sign * s.kerP p τ z := by
  have hBm : ∀ w : ℍ, BMinusKer τ ((1 : ℝ) +ᵥ w) = -BMinusKer τ w := fun w => by
    simp only [BMinusKer, P0, Fb_z_vadd_one]; ring
  have hAm : ∀ w : ℍ, AMinusKer τ w = PhiMinus τ w - π * I * (τ : ℂ) * BMinusKer τ w :=
    fun w => by unfold PhiMinus; ring
  cases p
  · cases s
    · simpa [Sector.kerP, Sector.Aker, Sector.sign] using APlusKer_z_vadd_one τ z
    · simp only [Sector.kerP, Sector.Aker, Sector.sign]
      rw [hAm, hAm, PhiMinus_z_vadd_one, hBm]; ring
  · cases s
    · simpa [Sector.kerP, Sector.Bker, Sector.sign] using BPlusKer_z_vadd_one τ z
    · simp only [Sector.kerP, Sector.Bker, Sector.sign]; rw [hBm]; ring
  · exact s.phi_z_vadd_one τ z

private lemma ofComplex_one_add {w : ℂ} (hw : 0 < w.im) :
    ofComplex (1 + w) = (1 : ℝ) +ᵥ ofComplex w := by
  have hw1 : 0 < (1 + w).im := by simpa using hw
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hw1,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  push_cast; ring

/-- Shift by `σ = ±1` in `z` multiplies a kernel by the sector sign. -/
private lemma Sector.kerP_ofComplex_add (s : Sector) (p : Part) (τ : ℍ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : 0 < w.im) :
    s.kerP p τ (ofComplex ((σ : ℂ) + w)) = s.sign * s.kerP p τ (ofComplex w) := by
  rcases hσ with rfl | rfl
  · rw [Complex.ofReal_one, ofComplex_one_add hw, s.kerP_z_vadd_one]
  · have hw' : 0 < ((((-1 : ℝ) : ℂ)) + w).im := by simpa using hw
    have h := s.kerP_z_vadd_one p τ (ofComplex ((((-1 : ℝ) : ℂ)) + w))
    rw [← ofComplex_one_add hw', show (1 : ℂ) + ((((-1 : ℝ) : ℂ)) + w) = w by push_cast; ring] at h
    rw [h, ← mul_assoc, ← sq, s.sign_sq, one_mul]

/-- `g3P` through the `S`-relation, for a complex argument. -/
private lemma Sector.g3P_ofComplex (s : Sector) (p : Part) (τ : ℍ) {w : ℂ} (hw : 0 < w.im) :
    s.g3P p τ (ofComplex w) = s.sign * w ^ 2 * s.kerP p τ (ofComplex (-w⁻¹)) := by
  rw [s.g3P_def, coe_ofComplex hw, ofComplex_neg_inv hw]

private lemma norm_cexp_piI_le_one {a : ℂ} (ha : 0 ≤ a.im) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖cexp (π * I * a * ρ)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have : (π * I * a * (ρ : ℂ)).re = -(π * a.im * ρ) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this]
  have := mul_nonneg (mul_nonneg Real.pi_pos.le ha) hρ
  linarith

private lemma im_neg_inv_nonneg {w : ℂ} (hw : 0 ≤ w.im) : 0 ≤ (-w⁻¹).im := by
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_nonneg hw (Complex.normSq_nonneg _)

/-- Uniform decay of the kernels high above `τ` in any column. -/
private lemma Sector.exists_bound_kerP_high (s : Sector) (p : Part) {τ : ℍ} (hτ : 1 / 2 ≤ τ.im)
    (hre : |τ.re| ≤ 1 / 2) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ z : ℍ, T₀ ≤ z.im → ‖s.kerP p τ z‖ ≤ C * Real.exp (-π * z.im) := by
  obtain ⟨M₀, c, hM₀, hc, hD⟩ := exists_denom_bounds_high_z
  obtain ⟨C, hC, hK⟩ := kernel_bounds_of_denom_bounds (R := 1 / 2) (by norm_num) hc
  refine ⟨C, τ.im + M₀, hC, fun z hz => ?_⟩
  have h := hK τ z hτ (by linarith) hre (hD τ z hτ hz)
  cases s <;> cases p
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

/-- Holomorphic extension across finitely many removable points. -/
private lemma exists_differentiableOn_extend {H : ℂ → ℂ} (sf : Finset ℂ) :
    ∀ {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ H (U \ (sf : Set ℂ)) →
      (∀ c ∈ sf, ∃ L : ℂ, Tendsto H (𝓝[≠] c) (𝓝 L)) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ ∀ w, w ∉ sf → G w = H w := by
  induction sf using Finset.induction_on with
  | empty => intro U _ hd _; exact ⟨H, by simpa using hd, fun _ _ => rfl⟩
  | @insert c sf' hnot ih =>
    intro U hU hd hlim
    have hU' : IsOpen (U \ {c}) := hU.sdiff isClosed_singleton
    have hd' : DifferentiableOn ℂ H ((U \ {c}) \ (sf' : Set ℂ)) :=
      hd.mono fun w hw => by
        simp only [Set.mem_sdiff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hw ⊢
        exact ⟨hw.1.1, hw.1.2, hw.2⟩
    obtain ⟨G₁, hG₁_diff, hG₁_eq⟩ :=
      ih hU' hd' (fun x hx => hlim x (Finset.mem_insert_of_mem hx))
    obtain ⟨L, hL⟩ := hlim c (Finset.mem_insert_self c sf')
    by_cases hcU : c ∈ U
    · let G : ℂ → ℂ := Function.update G₁ c L
      have hG₁_tend : Tendsto G₁ (𝓝[≠] c) (𝓝 L) := by
        refine hL.congr' ?_
        have hopen : IsOpen ((sf' : Set ℂ)ᶜ) := sf'.finite_toSet.isClosed.isOpen_compl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hnot)] with w hw
        exact (hG₁_eq w hw).symm
      have hG_diff : DifferentiableOn ℂ G U := by
        rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds hcU)]
        exact ⟨hG₁_diff.congr fun w hw => Function.update_of_ne hw.2 L G₁,
          continuousAt_update_same.mpr hG₁_tend⟩
      refine ⟨G, hG_diff, fun w hw => ?_⟩
      have hne : w ≠ c := fun h => hw (h ▸ Finset.mem_insert_self c sf')
      have hns' : w ∉ sf' := fun h => hw (Finset.mem_insert_of_mem h)
      simp only [G]; rw [Function.update_of_ne hne, hG₁_eq w hns']
    · refine ⟨G₁, hG₁_diff.mono fun w hw => ⟨hw, fun h => hcU (h ▸ hw)⟩,
        fun w hw => hG₁_eq w fun h => hw (Finset.mem_insert_of_mem h)⟩

/-- Removable singularity of an `A`/`B` kernel at the translates `τ ± 1` and `τ`. -/
private lemma Sector.exists_tendsto_kerP_at (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (hτ : 1 < τ.im) {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = -1) :
    ∃ L : ℂ, Tendsto (fun w => s.kerP p τ (ofComplex w)) (𝓝[≠] ((τ : ℂ) + n)) (𝓝 L) := by
  have h4 : E₄ τ ≠ 0 := E₄_ne_zero_of_im_gt_one hτ
  have h6 : E₆ τ ≠ 0 := E₆_ne_zero_of_im_gt_one hτ
  obtain ⟨L, hL⟩ : ∃ L : ℂ, Tendsto (fun w => s.kerP p τ (ofComplex w)) (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
    cases p
    · exact s.exists_tendsto_Aker_at_self h4 h6
    · exact s.exists_tendsto_Bker_at_self h4 h6
    · exact absurd rfl hp
  rcases hn with rfl | hn
  · simpa using ⟨L, hL⟩
  have hσ : ((n : ℝ) = 1 ∨ (n : ℝ) = -1) := by rcases hn with rfl | rfl <;> norm_num
  have hshift : Tendsto (fun w : ℂ => w - n) (𝓝[≠] ((τ : ℂ) + n)) (𝓝[≠] (τ : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun w : ℂ => w - n) (𝓝 ((τ : ℂ) + n)) (𝓝 ((τ : ℂ) + n - n)) :=
        (continuous_id.sub continuous_const).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
      intro h; exact hw (by rw [← h]; ring)
  refine ⟨s.sign * L, (tendsto_const_nhds.mul (hL.comp hshift)).congr' ?_⟩
  have hopen : IsOpen {w : ℂ | 0 < (w - n).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hmem : ((τ : ℂ) + n) ∈ {w : ℂ | 0 < (w - n).im} := by simpa using τ.im_pos
  filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with w hw
  simp only [Function.comp_apply]
  have h := s.kerP_ofComplex_add p τ hσ (w := w - n) hw
  rw [show ((n : ℝ) : ℂ) + (w - n) = w by push_cast; ring] at h
  exact h.symm

/-- Off the three translates `τ, τ ± 1`, an `A`/`B` kernel extends holomorphically to the whole
Fourier strip (`|Re τ| ≤ 1/2`, `Im τ > 3`). -/
private lemma Sector.exists_ext_kerP (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (hτ : 3 < τ.im) (hre : |τ.re| ≤ 1 / 2) :
    ∃ φ' : ℂ → ℂ, DifferentiableOn ℂ φ' fourierStrip ∧
      ∀ z ∈ fourierStrip, z.im ≠ τ.im → φ' z = s.kerP p τ (ofComplex z) := by
  classical
  let sf : Finset ℂ := {(τ : ℂ) + ((0 : ℤ) : ℂ), (τ : ℂ) + ((1 : ℤ) : ℂ), (τ : ℂ) + ((-1 : ℤ) : ℂ)}
  have hopen : IsOpen fourierStrip := isOpen_Ioo.reProdIm isOpen_Ioi
  have hd : DifferentiableOn ℂ (fun w => s.kerP p τ (ofComplex w))
      (fourierStrip \ (sf : Set ℂ)) := by
    intro w ⟨hw, hws⟩
    have hw' := mem_fourierStrip.mp hw
    have him : 0 < w.im := by linarith [hw'.2.2]
    have hdisj : ∀ γ : SL(2, ℤ), ofComplex w ≠ γ • τ := by
      intro γ heq
      have h13 : 1 / 3 < (γ • τ).im := by
        rw [← heq, (ofComplex_re_im him).2]; linarith [hw'.2.2]
      obtain ⟨m, hm⟩ := orbit_eq_vadd_of_three hτ γ h13
      have hwm : w = (τ : ℂ) + m := by
        have := congrArg (fun z : ℍ => (z : ℂ)) (heq.trans hm)
        simp only [coe_ofComplex him, UpperHalfPlane.coe_vadd] at this
        rw [this]; push_cast; ring
      have hre' : w.re = τ.re + m := by rw [hwm]; simp
      have hm1 : m = 0 ∨ m = 1 ∨ m = -1 := by
        have := abs_le.mp hre
        have hlo : (-2 : ℝ) < m := by linarith [hw'.1]
        have hhi : (m : ℝ) < 2 := by linarith [hw'.2.1]
        have : -2 < m := by exact_mod_cast hlo
        have : m < 2 := by exact_mod_cast hhi
        omega
      apply hws
      rcases hm1 with rfl | rfl | rfl <;> simp [sf, hwm]
    have := s.differentiableAt_kerP_z p hdisj
    rw [coe_ofComplex him] at this
    exact this.differentiableWithinAt
  obtain ⟨G, hG, hGeq⟩ := exists_differentiableOn_extend sf hopen hd (by
    intro c hc
    simp only [sf, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact s.exists_tendsto_kerP_at hp (by linarith) (Or.inl rfl)
    · exact s.exists_tendsto_kerP_at hp (by linarith) (Or.inr (Or.inl rfl))
    · exact s.exists_tendsto_kerP_at hp (by linarith) (Or.inr (Or.inr rfl)))
  refine ⟨G, hG, fun z _ hne => hGeq z ?_⟩
  simp only [sf, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h) <;> exact hne (by rw [h]; simp)

private lemma inv_ofReal_add_I_re_im (y : ℝ) :
    (((y : ℂ) + I)⁻¹).re = y / (y ^ 2 + 1) ∧ (((y : ℂ) + I)⁻¹).im = -(1 / (y ^ 2 + 1)) := by
  have h : Complex.normSq ((y : ℂ) + I) = y ^ 2 + 1 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [Complex.inv_re, Complex.inv_im, h]
  simp [div_eq_mul_inv]

private lemma bounds_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    |y / (y ^ 2 + 1)| ≤ 1 / 2 ∧ 1 / 2 ≤ 1 / (y ^ 2 + 1) ∧ 1 / (y ^ 2 + 1) ≤ 1 := by
  have hD : 0 < y ^ 2 + 1 := by positivity
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  · rw [div_le_div_iff₀ (by norm_num) hD]; linarith
  · rw [div_le_one hD]; nlinarith

/-- The arc `x ↦ σ - (x + σ + i)⁻¹`, `x ∈ [-σ, 0]`, lies in the Fourier strip at height `≤ 1`. -/
private lemma arcU_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : x ∈ Set.uIcc (-σ) 0) :
    (σ : ℂ) - ((x : ℂ) + σ + I)⁻¹ ∈ fourierStrip ∧
      ((σ : ℂ) - ((x : ℂ) + σ + I)⁻¹).im ≤ 1 := by
  have e : (x : ℂ) + σ + I = ((x + σ : ℝ) : ℂ) + I := by push_cast; ring
  rw [e, mem_fourierStrip]
  obtain ⟨hr, hi⟩ := inv_ofReal_add_I_re_im (x + σ)
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hr, hi]
  rcases hσ with rfl | rfl
  · rw [Set.uIcc_of_le (by norm_num)] at hx
    have hy0 : 0 ≤ x + 1 := by linarith [hx.1]
    obtain ⟨hq, h1, h2⟩ := bounds_of_abs_le_one (y := x + 1)
      (abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩)
    have hq0 : 0 ≤ (x + 1) / ((x + 1) ^ 2 + 1) := div_nonneg hy0 (by positivity)
    have := abs_le.mp hq
    refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rw [Set.uIcc_of_ge (by norm_num)] at hx
    have hy0 : x + -1 ≤ 0 := by linarith [hx.2]
    obtain ⟨hq, h1, h2⟩ := bounds_of_abs_le_one (y := x + -1)
      (abs_le.mpr ⟨by linarith [hx.1], by linarith⟩)
    have hq0 : (x + -1) / ((x + -1) ^ 2 + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hy0 (by positivity)
    have := abs_le.mp hq
    refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩

/-- The arc `x ↦ -(x - σ + i)⁻¹`, `x ∈ [σ, 0]`, lies in the Fourier strip at height `≤ 1`. -/
private lemma arcV_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : x ∈ Set.uIcc σ 0) :
    -((x : ℂ) - σ + I)⁻¹ ∈ fourierStrip ∧ (-((x : ℂ) - σ + I)⁻¹).im ≤ 1 := by
  have e : (x : ℂ) - σ + I = ((x - σ : ℝ) : ℂ) + I := by push_cast; ring
  rw [e, mem_fourierStrip]
  obtain ⟨hr, hi⟩ := inv_ofReal_add_I_re_im (x - σ)
  simp only [Complex.neg_re, Complex.neg_im, hr, hi]
  have hy : |x - σ| ≤ 1 := by
    rcases hσ with rfl | rfl
    · rw [Set.uIcc_of_ge (by norm_num)] at hx
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [Set.uIcc_of_le (by norm_num)] at hx
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hq, h1, h2⟩ := bounds_of_abs_le_one hy
  have := abs_le.mp hq
  refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩

private lemma alg_ray (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {u : ℝ} (hu : 0 < u) :
    ((u : ℂ) ^ 4)⁻¹ * ((((-σ : ℝ) : ℂ) + I / u) ^ 4)⁻¹ = (((σ : ℂ) + I * u) ^ 4)⁻¹ ∧
      -1 / (((-σ : ℝ) : ℂ) + I / u) = (σ : ℂ) + -((σ : ℂ) + I * u)⁻¹ := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hfac : (((-σ : ℝ) : ℂ) + I / u) = (I * σ / u) * ((σ : ℂ) + I * u) := by
    rcases hσ with rfl | rfl <;> field_simp <;> push_cast <;> ring_nf <;> simp [Complex.I_sq]
  have hIσ : (I * σ) ^ 4 = 1 := by
    rcases hσ with rfl | rfl <;> push_cast <;> ring_nf <;> simp [Complex.I_pow_four]
  refine ⟨?_, ?_⟩
  · rw [hfac, mul_pow, div_pow, hIσ, mul_inv, ← mul_assoc, one_div, inv_inv,
      inv_mul_cancel₀ (pow_ne_zero 4 hu0), one_mul]
  · have hne : (σ : ℂ) + I * u ≠ 0 := by
      intro h; have := congrArg Complex.im h
      exact hu.ne' (by simpa using this)
    have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hfac]
    field_simp
    linear_combination ((u : ℂ) - I * σ) * hσ2 + (-(u : ℂ) * σ ^ 2) * Complex.I_sq

private lemma alg_arcU (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x : ℝ) :
    (((σ : ℂ) - ((x : ℂ) + σ + I)⁻¹) ^ 4)⁻¹ * ((((x : ℂ) + σ + I)) ^ 2)⁻¹ =
        ((x : ℂ) + σ + I) ^ 2 * (((x : ℂ) + I) ^ 4)⁻¹ ∧
      (σ : ℂ) + -((σ : ℂ) - ((x : ℂ) + σ + I)⁻¹)⁻¹ = -1 / ((x : ℂ) + I) := by
  set z' : ℂ := (x : ℂ) + σ + I with hz'
  have hz : z' ≠ 0 := by intro h; have := congrArg Complex.im h; simp [z'] at this
  have hx : ((x : ℂ) + I) ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
  have hpu : (σ : ℂ) - z'⁻¹ = σ * ((x : ℂ) + I) / z' := by
    field_simp; rcases hσ with rfl | rfl <;> simp only [z'] <;> push_cast <;> ring
  have hσ4 : (σ : ℂ) ^ 4 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [hpu, div_pow, mul_pow, hσ4, one_mul]
    field_simp
  · rw [hpu]
    field_simp
    simp only [z']
    rcases hσ with rfl | rfl <;> push_cast <;> ring

private lemma norm_inv_pow_four_le_one {w : ℂ} (hw : 1 ≤ w.im) : ‖(w ^ 4)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (hw.trans ((le_abs_self _).trans
    (Complex.abs_im_le_norm w))))

private lemma norm_inv_ofReal_pow_four_le_one {u : ℝ} (hu : 1 ≤ u) : ‖((u : ℂ) ^ 4)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hu)

/-- **Key contour identity.** For `σ = ±1`, the Fourier transform of the left (`σ = 1`) or right
(`σ = -1`) half of the height-`1` rectangular operator is `sign` times the other half. -/
private lemma Sector.fourier_key (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ} (hτ : 3 < τ.im)
    (hre : |τ.re| ≤ 1 / 2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    -s.sign * I * (∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
        ((((-σ : ℝ) : ℂ) + I / u) ^ 4)⁻¹ *
          cexp (π * I * (-1 / (((-σ : ℝ) : ℂ) + I / u)) * (ρ : ℂ))) +
      (∫ x in (-σ)..0, s.g3P p τ (ofComplex (((x + σ : ℝ) : ℂ) + I)) *
        (((x : ℂ) + I) ^ 4)⁻¹ * cexp (π * I * (-1 / ((x : ℂ) + I)) * (ρ : ℂ))) =
    s.sign * (-s.sign * I * (∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ *
        s.kerP p τ (ofComplex (I * u)) * cexp (π * I * ((σ : ℂ) + I / u) * (ρ : ℂ))) +
      ∫ x in σ..0, s.g3P p τ (ofComplex (((x - σ : ℝ) : ℂ) + I)) *
        cexp (π * I * ((x : ℂ) + I) * (ρ : ℂ))) := by
  have hsq : s.sign ^ 2 = 1 := s.sign_sq
  have hsn : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨φ', hφ'd, hφ'eq⟩ := s.exists_ext_kerP hp hτ hre
  let k : ℂ → ℂ := fun u =>
    s.sign * (u ^ 4)⁻¹ * φ' u * cexp (π * I * ((σ : ℂ) + -u⁻¹) * (ρ : ℂ))
  have hstrip_ne : ∀ u ∈ fourierStrip, u ≠ 0 := fun u hu h => by
    have := (mem_fourierStrip.mp hu).2.2; rw [h, Complex.zero_im] at this; linarith
  have hk_d : DifferentiableOn ℂ k fourierStrip := by
    intro u hu
    have hu0 := hstrip_ne u hu
    have h1 : DifferentiableWithinAt ℂ (fun u : ℂ => s.sign * (u ^ 4)⁻¹) fourierStrip u :=
      (differentiableWithinAt_const _).mul
        ((differentiableWithinAt_id.pow 4).inv (pow_ne_zero 4 hu0))
    have h3 : DifferentiableWithinAt ℂ
        (fun u : ℂ => cexp (π * I * ((σ : ℂ) + -u⁻¹) * (ρ : ℂ))) fourierStrip u :=
      (((differentiableWithinAt_const _).mul ((differentiableWithinAt_const _).add
        (differentiableWithinAt_id.inv hu0).neg)).mul (differentiableWithinAt_const _)).cexp
    exact (h1.mul (hφ'd u hu)).mul h3
  obtain ⟨G, hG⟩ := exists_primitive_on_halfStrip (a := -11 / 10) (b := 11 / 10) (y₀ := 2 / 5)
    (by norm_num) hk_d
  have hk_c : ContinuousOn k fourierStrip := hk_d.continuousOn
  have hray_mem : ∀ c : ℝ, |c| ≤ 1 → ∀ u : ℝ, 1 ≤ u → (c : ℂ) + I * u ∈ fourierStrip := by
    intro c hc u hu
    rw [mem_fourierStrip]
    have := abs_le.mp hc
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ τ.im :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_hi_on_ray_AB hp
  have hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖s.kerP p τ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
    rw [ofComplex_I_mul hu0]
    exact hbd τ (by linarith) u hu0 hu1 (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu)
  have hφ_meas := s.aestronglyMeasurable_kerP_ray p (τ := τ) (by linarith)
  -- `φ' = φ` off height `Im τ`
  have hφ'_ray : ∀ c : ℝ, |c| ≤ 1 → ∀ u : ℝ, 1 < u → u ≠ τ.im →
      φ' ((c : ℂ) + I * u) = s.kerP p τ (ofComplex ((c : ℂ) + I * u)) := by
    intro c hc u hu hne
    exact hφ'eq _ (hray_mem c hc u hu.le) (by simpa using hne)
  -- pointwise ray identities
  have hI2 : ∀ u : ℝ, 1 < u → u ≠ τ.im →
      ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
        cexp (π * I * ((σ : ℂ) + I / u) * (ρ : ℂ)) = s.sign * k (I * u) := by
    intro u hu hne
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hφ := hφ'_ray 0 (by simp) u hu hne
    simp only [Complex.ofReal_zero, zero_add] at hφ
    have e1 : ((I * (u : ℂ)) ^ 4)⁻¹ = ((u : ℂ) ^ 4)⁻¹ := by
      rw [mul_pow, Complex.I_pow_four, one_mul]
    have e2 : (σ : ℂ) + -(I * (u : ℂ))⁻¹ = σ + I / u := by
      rw [mul_inv, Complex.inv_I]; ring
    simp only [k, e1, e2, hφ]
    linear_combination (-(((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
      cexp (π * I * ((σ : ℂ) + I / u) * (ρ : ℂ)))) * hsq
  have hI1 : ∀ u : ℝ, 1 < u → u ≠ τ.im →
      ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) * ((((-σ : ℝ) : ℂ) + I / u) ^ 4)⁻¹ *
        cexp (π * I * (-1 / (((-σ : ℝ) : ℂ) + I / u)) * (ρ : ℂ)) = k (σ + I * u) := by
    intro u hu hne
    obtain ⟨a1, a2⟩ := alg_ray σ hσ (by linarith : (0 : ℝ) < u)
    have hφ := hφ'_ray σ hσ1 u hu hne
    have hsh := s.kerP_ofComplex_add p τ hσ (w := I * u) (by simp; linarith)
    simp only [k, hφ, hsh, a2]
    rw [show ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
        ((((-σ : ℝ) : ℂ) + I / u) ^ 4)⁻¹ =
        (((u : ℂ) ^ 4)⁻¹ * ((((-σ : ℝ) : ℂ) + I / u) ^ 4)⁻¹) * s.kerP p τ (ofComplex (I * u))
      by ring, a1]
    linear_combination (-((((σ : ℂ) + I * u) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
      cexp (π * I * ((σ : ℂ) + -((σ : ℂ) + I * u)⁻¹) * (ρ : ℂ)))) * hsq
  -- integrability on the rays
  have hint_gen : ∀ g : ℝ → ℂ, ContinuousOn g (Set.Ioi 1) → (∀ u ∈ Set.Ioi (1 : ℝ), ‖g u‖ ≤ 1) →
      IntegrableOn (fun u : ℝ => g u * s.kerP p τ (ofComplex (I * u))) (Set.Ioi 1) := by
    intro g hg hg1
    have hexp : IntegrableOn (fun u : ℝ => C * Real.exp (-π * u)) (Set.Ioi 1) volume :=
      (exp_neg_integrableOn_Ioi 1 Real.pi_pos).const_mul C
    refine hexp.mono' ((hg.aestronglyMeasurable measurableSet_Ioi).mul hφ_meas) ?_
    filter_upwards [hφ_bd, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    rw [norm_mul]
    calc ‖g u‖ * ‖s.kerP p τ (ofComplex (I * (u : ℂ)))‖ ≤ 1 * (C * Real.exp (-π * u)) :=
          mul_le_mul (hg1 u hu1) hu (norm_nonneg _) zero_le_one
      _ = C * Real.exp (-π * u) := one_mul _
  have h0 : IntegrableOn (fun u : ℝ => k (I * u)) (Set.Ioi 1) := by
    refine (hint_gen (fun u : ℝ => s.sign * (((u : ℂ) ^ 4)⁻¹ *
      cexp (π * I * ((σ : ℂ) + I / u) * (ρ : ℂ)))) ?_ ?_).congr_fun_ae ?_
    · intro u hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.out])
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := first | exact hu0 | exact pow_ne_zero _ hu0)
    · intro u hu
      have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
      rw [norm_mul, norm_mul, hsn, one_mul]
      have h3 := norm_cexp_piI_le_one (a := (σ : ℂ) + I / u) (by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_ofReal_im,
          Complex.I_im]; positivity) hρ
      calc ‖((u : ℂ) ^ 4)⁻¹‖ * ‖cexp (π * I * ((σ : ℂ) + I / u) * (ρ : ℂ))‖ ≤ 1 * 1 :=
            mul_le_mul (norm_inv_ofReal_pow_four_le_one hu1) h3 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    · filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      have := hI2 u hu1 hu
      linear_combination (s.sign) * this + k (I * u) * hsq
  have hk1 : ∀ u : ℝ, 1 < u → u ≠ τ.im →
      k (σ + I * u) = ((((σ : ℂ) + I * u) ^ 4)⁻¹ *
        cexp (π * I * ((σ : ℂ) + -((σ : ℂ) + I * u)⁻¹) * (ρ : ℂ))) *
          s.kerP p τ (ofComplex (I * u)) := by
    intro u hu hne
    have hφ := hφ'_ray σ hσ1 u hu hne
    have hsh := s.kerP_ofComplex_add p τ hσ (w := I * u) (by simp; linarith)
    simp only [k, hφ, hsh]
    linear_combination ((((σ : ℂ) + I * u) ^ 4)⁻¹ *
        cexp (π * I * ((σ : ℂ) + -((σ : ℂ) + I * u)⁻¹) * (ρ : ℂ)) *
          s.kerP p τ (ofComplex (I * u))) * hsq
  have h1 : IntegrableOn (fun u : ℝ => k (σ + I * u)) (Set.Ioi 1) := by
    refine (hint_gen (fun u : ℝ => (((σ : ℂ) + I * u) ^ 4)⁻¹ *
      cexp (π * I * ((σ : ℂ) + -((σ : ℂ) + I * u)⁻¹) * (ρ : ℂ))) ?_ ?_).congr_fun_ae ?_
    · intro u hu
      have hw0 : (σ : ℂ) + I * u ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith [hu.out]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := first | exact hw0 | exact pow_ne_zero _ hw0)
    · intro u hu
      have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
      have hw : 1 ≤ ((σ : ℂ) + I * u).im := by simpa using hu1
      have h3 := norm_cexp_piI_le_one (a := (σ : ℂ) + -((σ : ℂ) + I * u)⁻¹) (by
        simpa using im_neg_inv_nonneg (w := (σ : ℂ) + I * u) (by linarith)) hρ
      rw [norm_mul]
      calc ‖(((σ : ℂ) + I * u) ^ 4)⁻¹‖ *
            ‖cexp (π * I * ((σ : ℂ) + -((σ : ℂ) + I * u)⁻¹) * (ρ : ℂ))‖ ≤ 1 * 1 :=
            mul_le_mul (norm_inv_pow_four_le_one hw) h3 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    · filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
      exact (hk1 u hu1 hu).symm
  -- decay of the horizontal integrals at height `T`
  obtain ⟨C₂, T₀, hC₂, hhigh⟩ := s.exists_bound_kerP_high p (τ := τ) (by linarith) hre
  have hdec : Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..σ, k (x + I * T)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => C₂ * Real.exp (-π * T) * |σ - 0|) atTop (𝓝 0) := by
      have he : Tendsto (fun T : ℝ => Real.exp (-π * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos] : -π < 0))
      simpa using (he.const_mul C₂).mul_const |σ - 0|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (max (max T₀ 1) (τ.im + 1))] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hT1 : 1 ≤ T := le_trans (le_max_right _ _) ((le_max_left _ _).trans hT)
    have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) ((le_max_left _ _).trans hT)
    have hTτ : τ.im + 1 ≤ T := (le_max_right _ _).trans hT
    have hx1 : |x| ≤ 1 := by
      have := abs_le.mp hσ1
      rcases le_total 0 σ with h | h
      · rw [Set.uIoc_of_le h] at hx; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [Set.uIoc_of_ge h] at hx; exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hmem := hray_mem x hx1 T hT1
    have hw : ((x : ℂ) + I * T).im = T := by simp
    have hφeq : φ' ((x : ℂ) + I * T) = s.kerP p τ (ofComplex ((x : ℂ) + I * T)) :=
      hφ'eq _ hmem (by rw [hw]; linarith)
    have hw0 : 0 < ((x : ℂ) + I * T).im := by rw [hw]; linarith
    have h2 : ‖s.kerP p τ (ofComplex ((x : ℂ) + I * T))‖ ≤ C₂ * Real.exp (-π * T) := by
      have := hhigh (ofComplex ((x : ℂ) + I * T)) (by rw [(ofComplex_re_im hw0).2, hw]; exact hT0)
      rwa [(ofComplex_re_im hw0).2, hw] at this
    have h1' := norm_inv_pow_four_le_one (w := (x : ℂ) + I * T) (by rw [hw]; exact hT1)
    have h3 := norm_cexp_piI_le_one (a := (σ : ℂ) + -((x : ℂ) + I * T)⁻¹) (by
      simpa using im_neg_inv_nonneg (w := (x : ℂ) + I * T) hw0.le) hρ
    simp only [k, norm_mul, hsn, hφeq, one_mul]
    calc ‖(((x : ℂ) + I * T) ^ 4)⁻¹‖ * ‖s.kerP p τ (ofComplex ((x : ℂ) + I * T))‖ *
          ‖cexp (π * I * ((σ : ℂ) + -((x : ℂ) + I * T)⁻¹) * (ρ : ℂ))‖ ≤
          1 * (C₂ * Real.exp (-π * T)) * 1 := by gcongr
      _ = C₂ * Real.exp (-π * T) := by ring
  have hray := ray_pair_eq hσ1 hG hk_c h0 h1 hdec
  rw [integral_sub h0 h1, mul_sub] at hray
  -- the two arcs
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hA1 : (∫ x in (-σ)..0, s.g3P p τ (ofComplex (((x + σ : ℝ) : ℂ) + I)) *
      (((x : ℂ) + I) ^ 4)⁻¹ * cexp (π * I * (-1 / ((x : ℂ) + I)) * (ρ : ℂ))) =
      s.sign * (G ((σ : ℂ) - ((σ : ℂ) + I)⁻¹) - G ((σ : ℂ) + I)) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (σ : ℂ) - ((x : ℂ) + σ + I)⁻¹)
        ((((x : ℂ) + σ + I) ^ 2)⁻¹) x := by
      intro x
      have hne : (x : ℂ) + σ + I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      have h := (((hasDerivAt_id x).ofReal_comp).add_const ((σ : ℂ) + I)).inv
        (by simpa [add_assoc] using hne)
      convert h.const_sub (σ : ℂ) using 1
      · funext y; simp [add_assoc]
      · simp [add_assoc, neg_div]
    have hcalc := integral_comp_mul_deriv_eq_sub hG hk_c
      (p := fun x : ℝ => (σ : ℂ) - ((x : ℂ) + σ + I)⁻¹)
      (p' := fun x : ℝ => (((x : ℂ) + σ + I) ^ 2)⁻¹) (a := -σ) (b := 0)
      (fun t _ => hd t) (fun t _ => by
        have hne : (t : ℂ) + σ + I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := exact pow_ne_zero _ hne))
      (fun t ht => (arcU_mem hσ ht).1)
    simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, neg_add_cancel] at hcalc
    rw [Complex.inv_I, sub_neg_eq_add] at hcalc
    rw [← hcalc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨hmem, him1⟩ := arcU_mem hσ ht
    set z' : ℂ := (t : ℂ) + σ + I with hz'
    have ez : ((t + σ : ℝ) : ℂ) + I = z' := by rw [hz']; push_cast; ring
    have hz'im : 0 < z'.im := by simp [z']
    have hpuim : 0 < (-z'⁻¹).im := by
      have := (mem_fourierStrip.mp hmem).2.2
      have e : ((σ : ℂ) - z'⁻¹).im = (-z'⁻¹).im := by simp [sub_eq_add_neg]
      linarith
    have hφ1 : φ' ((σ : ℂ) - z'⁻¹) = s.kerP p τ (ofComplex ((σ : ℂ) - z'⁻¹)) :=
      hφ'eq _ hmem (by linarith)
    have hsh := s.kerP_ofComplex_add p τ hσ (w := -z'⁻¹) hpuim
    rw [← sub_eq_add_neg] at hsh
    obtain ⟨a1, a2⟩ := alg_arcU σ hσ t
    rw [← hz'] at a1 a2
    simp only [k, ez, s.g3P_ofComplex p τ hz'im, hφ1, hsh, a2]
    linear_combination (-(s.sign * s.kerP p τ (ofComplex (-z'⁻¹)) *
        cexp (π * I * (-1 / ((t : ℂ) + I)) * (ρ : ℂ)) * (z' ^ 2 * (((t : ℂ) + I) ^ 4)⁻¹))) * hsq +
      (-(s.sign ^ 3 * s.kerP p τ (ofComplex (-z'⁻¹)) *
        cexp (π * I * (-1 / ((t : ℂ) + I)) * (ρ : ℂ)))) * a1
  have hA2 : (∫ x in σ..0, s.g3P p τ (ofComplex (((x - σ : ℝ) : ℂ) + I)) *
      cexp (π * I * ((x : ℂ) + I) * (ρ : ℂ))) = G (-(-(σ : ℂ) + I)⁻¹) - G I := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -((x : ℂ) - σ + I)⁻¹)
        ((((x : ℂ) - σ + I) ^ 2)⁻¹) x := by
      intro x
      have hne : (x : ℂ) - σ + I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this
      have h := (((hasDerivAt_id x).ofReal_comp).add_const (-(σ : ℂ) + I)).inv
        (by simpa [sub_eq_add_neg, add_assoc] using hne)
      convert h.neg using 1
      · funext y; simp [sub_eq_add_neg, add_assoc]
      · simp [sub_eq_add_neg, add_assoc, neg_div]
    have hcalc := integral_comp_mul_deriv_eq_sub hG hk_c
      (p := fun x : ℝ => -((x : ℂ) - σ + I)⁻¹)
      (p' := fun x : ℝ => (((x : ℂ) - σ + I) ^ 2)⁻¹) (a := σ) (b := 0)
      (fun t _ => hd t) (fun t _ => by
        have hne : (t : ℂ) - σ + I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := exact pow_ne_zero _ hne))
      (fun t ht => (arcV_mem hσ ht).1)
    simp only [Complex.ofReal_zero, zero_sub, sub_self, zero_add] at hcalc
    rw [Complex.inv_I, neg_neg] at hcalc
    rw [← hcalc]
    refine intervalIntegral.integral_congr fun t ht => ?_
    obtain ⟨hmem, him1⟩ := arcV_mem hσ ht
    set w : ℂ := (t : ℂ) - σ + I with hw'
    have ew : ((t - σ : ℝ) : ℂ) + I = w := by rw [hw']; push_cast; ring
    have hwim : 0 < w.im := by simp [w]
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hwim; exact lt_irrefl 0 hwim
    have hφ1 : φ' (-w⁻¹) = s.kerP p τ (ofComplex (-w⁻¹)) := hφ'eq _ hmem (by linarith)
    have e1 : ((-w⁻¹) ^ 4)⁻¹ = w ^ 4 := by
      rw [neg_pow, inv_pow]; norm_num
    have e2 : (σ : ℂ) + -(-w⁻¹)⁻¹ = (t : ℂ) + I := by rw [inv_neg, inv_inv, neg_neg, hw']; ring
    simp only [k, ew, s.g3P_ofComplex p τ hwim, hφ1, e1, e2]
    field_simp
  have hc : (σ : ℂ) - ((σ : ℂ) + I)⁻¹ = -(-(σ : ℂ) + I)⁻¹ := by
    have h1 : (σ : ℂ) + I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
    have h2 : -(σ : ℂ) + I ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this
    field_simp
    linear_combination (-(σ : ℂ) + I - I) * hσ2 + (σ : ℂ) * Complex.I_sq
  have hR1 : (∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
      ((((-σ : ℝ) : ℂ) + I / u) ^ 4)⁻¹ *
        cexp (π * I * (-1 / (((-σ : ℝ) : ℂ) + I / u)) * (ρ : ℂ))) =
      ∫ u in Set.Ioi (1 : ℝ), k (σ + I * u) := by
    refine integral_congr_ae ?_
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    exact hI1 u hu1 hu
  have hR0 : (∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * s.kerP p τ (ofComplex (I * u)) *
      cexp (π * I * ((σ : ℂ) + I / u) * (ρ : ℂ))) = s.sign * ∫ u in Set.Ioi (1 : ℝ), k (I * u) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    exact hI2 u hu1 hu
  rw [hR1, hR0, hA1, hA2, hc]
  linear_combination (s.sign) * hray + (s.sign * I * ∫ u in Set.Ioi (1 : ℝ), k (I * u)) * hsq

/-- Fourier transform of a vertical-ray piece. -/
private lemma fourier_vertPiece {φ : ℍ → ℂ} {C : ℝ} (c : ℝ)
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi 1)))
    (hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi 1)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) (ξ : E8) :
    𝓕 (fun x : E8 => ∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ξ =
      ∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        (((c : ℂ) + I / (u : ℂ)) ^ 4)⁻¹ *
          cexp (π * I * (-1 / ((c : ℂ) + I / (u : ℂ))) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have hint0 : IntegrableOn (fun u : ℝ => ‖φ (ofComplex (I * (u : ℂ)))‖) (Set.Ioi 1) volume := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] :
      -π < 0) 1).const_mul C) hφ_meas.norm ?_
    filter_upwards [hφ_bd] with u hu
    rwa [norm_norm]
  refine fourier_gaussianIntegral (h := fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))))
    (γ := fun u : ℝ => (c : ℂ) + I / (u : ℂ)) measurableSet_Ioi
    ((by fun_prop : Measurable fun u : ℝ => ((u : ℂ) ^ 4)⁻¹).aestronglyMeasurable.mul hφ_meas)
    (by fun_prop : Measurable fun u : ℝ => (c : ℂ) + I / (u : ℂ)).aestronglyMeasurable
    (fun u hu => ?_) ?_ ξ
  · have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    simp [Complex.div_ofReal_im, hu0]
  · refine hint0.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le,
      Complex.add_im, Complex.ofReal_im, Complex.div_ofReal_im, Complex.I_im, zero_add]
    field_simp

/-- Fourier transform of the upper imaginary-axis piece. -/
private lemma fourier_upPiece {φ : ℍ → ℂ} {C : ℝ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi 1)))
    (hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi 1)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) (ξ : E8) :
    𝓕 (fun x : E8 => ∫ t in Set.Ioi (1 : ℝ), φ (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ξ =
      ∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        cexp (π * I * (((0 : ℝ) : ℂ) + I / (u : ℂ)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have e : (fun x : E8 => ∫ t in Set.Ioi (1 : ℝ), φ (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) = fun x : E8 => ∫ t in Set.Ioi (1 : ℝ),
        φ (ofComplex (I * (t : ℂ))) * cexp (π * I * (I * (t : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
    have h : ∀ t r : ℂ, (π : ℂ) * I * (I * t) * r = -π * t * r := fun t r => by
      linear_combination ((π : ℂ) * t * r) * Complex.I_sq
    simp only [h]
  have hint0 : IntegrableOn (fun u : ℝ => ‖φ (ofComplex (I * (u : ℂ)))‖ * (u ^ 4)⁻¹)
      (Set.Ioi 1) volume := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] :
      -π < 0) 1).const_mul C) (hφ_meas.norm.mul
        (by fun_prop : Measurable fun u : ℝ => (u ^ 4)⁻¹).aestronglyMeasurable) ?_
    filter_upwards [hφ_bd, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    have hu4 : (u ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hu1.le)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity)]
    calc ‖φ (ofComplex (I * (u : ℂ)))‖ * (u ^ 4)⁻¹ ≤ ‖φ (ofComplex (I * (u : ℂ)))‖ * 1 := by
          gcongr
      _ ≤ _ := by rw [mul_one]; exact hu
  rw [e, fourier_gaussianIntegral (h := fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
    (γ := fun u : ℝ => I * (u : ℂ)) measurableSet_Ioi hφ_meas
    (by fun_prop : Measurable fun u : ℝ => I * (u : ℂ)).aestronglyMeasurable
    (fun u hu => by simpa using lt_trans one_pos hu) ?_ ξ]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans one_pos hu).ne'
    have e1 : ((I * (u : ℂ)) ^ 4)⁻¹ = ((u : ℂ) ^ 4)⁻¹ := by
      rw [mul_pow, show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; simp, one_mul]
    have e2 : -1 / (I * (u : ℂ)) = ((0 : ℝ) : ℂ) + I / (u : ℂ) := by
      field_simp; ring_nf; rw [Complex.I_sq]; simp
    simp only [e1, e2]; ring
  · refine hint0.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp

/-- Fourier transform of a horizontal piece at height `1`. -/
private lemma fourier_horPiece {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ} (hg : Continuous g) (ξ : E8) :
    𝓕 (fun x : E8 => ∫ t in a..b, g t * cexp (π * I * ((t : ℂ) + I) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ξ =
      ∫ t in a..b, g t * (((t : ℂ) + I) ^ 4)⁻¹ *
        cexp (π * I * (-1 / ((t : ℂ) + I)) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [intervalIntegral.integral_of_le hab]
  refine fourier_gaussianIntegral (h := g) (γ := fun t : ℝ => (t : ℂ) + I) measurableSet_Ioc
    hg.aestronglyMeasurable (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + I).aestronglyMeasurable
    (fun t _ => by simp) ?_ ξ
  have : (fun t : ℝ => ‖g t‖ * ((((t : ℂ) + I)).im ^ 4)⁻¹) = fun t => ‖g t‖ := by
    funext t; simp
  rw [this]
  exact hg.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma vert_zero_eq {φ : ℍ → ℂ} (ρ : ℝ) :
    (∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        ((((0 : ℝ) : ℂ) + I / (u : ℂ)) ^ 4)⁻¹ *
          cexp (π * I * (-1 / (((0 : ℝ) : ℂ) + I / (u : ℂ))) * (ρ : ℂ))) =
      ∫ t in Set.Ioi (1 : ℝ), φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (ρ : ℂ)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans one_pos hu).ne'
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; simp
  have e1 : (((0 : ℝ) : ℂ) + I / (u : ℂ)) ^ 4 = ((u : ℂ) ^ 4)⁻¹ := by
    rw [Complex.ofReal_zero, zero_add, div_pow, hI4, one_div]
  have e2 : -1 / (((0 : ℝ) : ℂ) + I / (u : ℂ)) = I * u := by
    rw [Complex.ofReal_zero, zero_add]; field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [e1, e2, inv_inv]
  have e3 : (π : ℂ) * I * (I * u) * ρ = -π * u * ρ := by
    linear_combination ((π : ℂ) * u * ρ) * Complex.I_sq
  rw [e3]; field_simp

/-- **Fourier eigenfunction identity** for the `hi` family of the `A`/`B` parts, in the
fundamental strip high up: `𝓕 (hiP p τ) = sign s • hiP p τ`. -/
private lemma Sector.fourier_hiP_strip (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (hτ : 3 < τ.im) (hre : |τ.re| ≤ 1 / 2) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (s.hiP p τ) = s.sign • s.hiP p τ := by
  have him : (11 / 10 : ℝ) ≤ τ.im := by linarith
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_hi_on_ray_AB hp
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ τ.im :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hφ_meas := s.aestronglyMeasurable_kerP_ray p him
  have hφ_bd : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi 1)),
      ‖s.kerP p τ (ofComplex (I * (u : ℂ)))‖ ≤ C₁ * Real.exp (-π * u) := by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
    rw [ofComplex_I_mul hu0]
    exact h₁ τ him u hu0 hu1 (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu)
  let gL : ℝ → ℂ := fun x => s.g3P p τ (ofComplex (((x + 1 : ℝ) : ℂ) + I))
  let gR : ℝ → ℂ := fun x => s.g3P p τ (ofComplex (((x - 1 : ℝ) : ℂ) + I))
  have hgL : Continuous gL := by
    have e : gL = fun x : ℝ => s.g3P p τ (ofComplex (((x + 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
      funext x; simp only [gL, Complex.ofReal_one, one_mul]
    rw [e]; exact s.continuous_g3P_line_one p him (continuous_id.add continuous_const)
  have hgR : Continuous gR := by
    have e : gR = fun x : ℝ => s.g3P p τ (ofComplex (((x - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
      funext x; simp only [gR, Complex.ofReal_one, one_mul]
    rw [e]; exact s.continuous_g3P_line_one p him (continuous_id.sub continuous_const)
  obtain ⟨fvM, hfvM, -, -, -⟩ := exists_schwartzMap_vertPiece one_pos hC₁.le (-1) hφ_meas hφ_bd
  obtain ⟨fvP, hfvP, -, -, -⟩ := exists_schwartzMap_vertPiece one_pos hC₁.le 1 hφ_meas hφ_bd
  obtain ⟨fv0, hfv0, -, -, -⟩ := exists_schwartzMap_vertPiece one_pos hC₁.le 0 hφ_meas hφ_bd
  obtain ⟨fup, hfup, -, -, -⟩ := exists_schwartzMap_upPiece one_pos hC₁.le hφ_meas hφ_bd
  obtain ⟨fL, hfL, -, -, -⟩ := exists_schwartzMap_horPiece (by norm_num : (-1 : ℝ) ≤ 0) one_pos
    hC₂.le hgL.aestronglyMeasurable (fun x hx => by
      simpa only [gL, Complex.ofReal_one, one_mul] using
        h₂ τ him (x + 1) (by linarith [hx.1]) (by linarith [hx.2]))
  obtain ⟨fR, hfR, -, -, -⟩ := exists_schwartzMap_horPiece (by norm_num : (0 : ℝ) ≤ 1) one_pos
    hC₂.le hgR.aestronglyMeasurable (fun x hx => by
      simpa only [gR, Complex.ofReal_one, one_mul] using
        h₂ τ him (x - 1) (by linarith [hx.1]) (by linarith [hx.2]))
  have hfL' : ∀ x : E8, fL x = ∫ t in (-1 : ℝ)..0,
      gL t * cexp (π * I * ((t : ℂ) + I) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := fun x => by
    rw [hfL]; simp only [Complex.ofReal_one, one_mul]
  have hfR' : ∀ x : E8, fR x = ∫ t in (0 : ℝ)..1,
      gR t * cexp (π * I * ((t : ℂ) + I) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := fun x => by
    rw [hfR]; simp only [Complex.ofReal_one, one_mul]
  have hrep : s.hiP p τ = (1 / 2 : ℂ) •
      ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup) := by
    ext x
    rw [s.hiP_apply hp (by simpa using him), UpperHalfPlane.ofComplex_apply]
    set φ := s.kerP p τ
    have hcexp_vert : ∀ (c : ℝ) (u : ℝ), (0 : ℝ) < u →
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c u hu
      rw [← Complex.exp_add]
      congr 1
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      field_simp [hu0]; ring_nf; rw [Complex.I_sq]; ring
    have hfv_rel : ∀ c : ℝ,
        (∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
        cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ∫ u in Set.Ioi (1 : ℝ), ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hcexp_vert c u (one_pos.trans hu)]; ring
    simp only [TrectVal, TraysVal, TvertVal, ThorLVal, ThorRVal, TupVal, smul_apply, add_apply,
      sub_apply, smul_eq_mul, hfvM, hfvP, hfv0, hfL', hfR', hfup, hfv_rel, inv_one, gL, gR]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, mul_neg, neg_mul, mul_one]
    ring
  have hF : ∀ (f : 𝓢(E8, ℂ)) (ξ : E8),
      FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) f ξ = 𝓕 (⇑f) ξ := fun f ξ => by
    rw [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe]
  ext ξ
  have hρ : (0 : ℝ) ≤ ‖ξ‖ ^ 2 := by positivity
  have FM := fourier_vertPiece (-1) hφ_meas hφ_bd ξ
  have FP := fourier_vertPiece 1 hφ_meas hφ_bd ξ
  have F0 := fourier_vertPiece 0 hφ_meas hφ_bd ξ
  have FU := fourier_upPiece hφ_meas hφ_bd ξ
  have FL := fourier_horPiece (by norm_num : (-1 : ℝ) ≤ 0) hgL ξ
  have FR := fourier_horPiece (by norm_num : (0 : ℝ) ≤ 1) hgR ξ
  rw [← funext hfvM, ← hF] at FM
  rw [← funext hfvP, ← hF] at FP
  rw [vert_zero_eq, ← hfup ξ, ← funext hfv0, ← hF] at F0
  rw [← hfv0 ξ, ← funext hfup, ← hF] at FU
  rw [← funext hfL', ← hF] at FL
  rw [← funext hfR', ← hF] at FR
  have k1 := s.fourier_key hp hτ hre (σ := 1) (Or.inl rfl) hρ
  have k2 := s.fourier_key hp hτ hre (σ := -1) (Or.inr rfl) hρ
  simp only [gL, gR] at FL FR
  rw [← FM, ← FL, intervalIntegral.integral_symm, ← hfvP ξ] at k1
  simp only [neg_neg, ← sub_eq_add_neg, sub_neg_eq_add] at k2
  rw [← FP, intervalIntegral.integral_symm, ← FR, ← hfvM ξ] at k2
  simp only [gL, gR] at hfL' hfR'
  rw [← hfR' ξ] at k1
  rw [← hfL' ξ] at k2
  rw [hrep]
  simp only [map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, smul_eq_mul]
  rw [F0, FU]
  linear_combination (1 / 2 : ℂ) * k1 + (1 / 2 : ℂ) * k2 + (-I * fv0 ξ) * s.sign_sq

/-- Fourier eigenfunction identity for the `hi` family of the `A`/`B` parts, for `Im τ > 3`. -/
private lemma Sector.fourier_hiP (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℂ} (hτ : 3 < τ.im) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (s.hiP p τ) = s.sign • s.hiP p τ := by
  have h := s.hiP_add_int hp (w := τ - (round τ.re : ℤ)) (by simp; linarith) (round τ.re)
  rw [sub_add_cancel] at h
  let τ' : ℍ := ⟨τ - (round τ.re : ℤ), by simp; linarith⟩
  have h' := s.fourier_hiP_strip hp (τ := τ') (by simp [τ']; linarith)
    (by simpa [τ'] using abs_sub_round τ.re)
  rw [h]; exact h'

/-- Fourier eigenfunction identity for the `hi` family of the full kernel, for `Im τ > 3`. -/
private lemma Sector.fourier_hiF (s : Sector) {τ : ℂ} (hτ : 3 < τ.im) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (s.hiF τ) = s.sign • s.hiF τ := by
  simp only [Sector.hiF, map_add, map_smul, s.fourier_hiP (p := .A) (by decide) hτ,
    s.fourier_hiP (p := .B) (by decide) hτ, smul_add, smul_comm s.sign]

/-- **Fourier eigenfunction identity** for the global family: `𝓕 (F_s τ) = s • F_s τ` for
`Im τ > 3` (PART A1). -/
private lemma Sector.fourier_globF (s : Sector) {τ : ℂ} (hτ : 3 < τ.im) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (s.globF τ) = s.sign • s.globF τ := by
  rw [s.globF_eq_hiF (by linarith)]; exact s.fourier_hiF hτ

end FourierHi

/-! ### Section 5B: the `τ`-`S`-law of the `B` kernels (PART A2, `U₂` kernel)

The third cocycle component is `U₂(τ) = τ⁻⁴ F(S•τ + 1)`. Its contour representation for large
`Im τ` uses the kernel `τ⁻⁴ B(S•τ, z)`, which these lemmas rewrite in terms of kernels that are
holomorphic in `τ` on `ℍ`: `τ² B₊ − (2i/π) τ A₊ + (2i/π) H₂` in the plus sector and
`(2i/π) P_S` in the minus sector. -/

section U2Kernel

/-- The kernel `τ⁻⁴ B_s(S•τ, z)`, written without `S•τ`. -/
private def Sector.u2Ker : Sector → ℍ → ℍ → ℂ
  | .plus => fun τ z => (τ : ℂ) ^ 2 * BPlusKer τ z - (2 * I / π) * (τ : ℂ) * APlusKer τ z +
      (2 * I / π) * H2 τ z
  | .minus => fun τ z => (2 * I / π) * PS τ z

private lemma BPlusKer_tau_S_smul (τ z : ℍ) :
    ((τ : ℂ) ^ 4)⁻¹ * BPlusKer (ModularGroup.S • τ) z =
      (τ : ℂ) ^ 2 * BPlusKer τ z - (2 * I / π) * (τ : ℂ) * APlusKer τ z +
        (2 * I / π) * H2 τ z := by
  unfold BPlusKer APlusKer Ga Gb
  rw [H6_tau_S_smul, H4_tau_S_smul, H2_tau_S_smul, E2_S_smul, E₄_S_smul, E₆_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  linear_combination (-108 * H2 τ z) * I_sq

private lemma BMinusKer_tau_S_smul (τ z : ℍ) :
    ((τ : ℂ) ^ 4)⁻¹ * BMinusKer (ModularGroup.S • τ) z = (2 * I / π) * PS τ z := by
  unfold BMinusKer PS P0; ring

/-- **`τ`-`S`-law of the `B` kernel:** `τ⁻⁴ B_s(S•τ, z) = u2Ker_s(τ, z)`. -/
private lemma Sector.Bker_tau_S_smul (s : Sector) (τ z : ℍ) :
    ((τ : ℂ) ^ 4)⁻¹ * s.Bker (ModularGroup.S • τ) z = s.u2Ker τ z := by
  cases s
  · exact BPlusKer_tau_S_smul τ z
  · exact BMinusKer_tau_S_smul τ z

/-- The `S`-transformed side: `τ⁻⁴ g_{3,B}(S•τ, z) = sign · z² · u2Ker_s(τ, S•z)`. -/
private lemma Sector.g3B_tau_S_smul (s : Sector) (τ z : ℍ) :
    ((τ : ℂ) ^ 4)⁻¹ * s.g3B (ModularGroup.S • τ) z =
      s.sign * (z : ℂ) ^ 2 * s.u2Ker τ (ModularGroup.S • z) := by
  rw [s.g3B_def, ← s.Bker_tau_S_smul]; ring

end U2Kernel

/-! ### Section 5C: height-`1` operators of strip kernels on `0 < Re τ < 1`

The `U₂` component of the cocycle needs the height-`1` rectangular operator of kernels that are
neither `1`-periodic in `τ` nor regular at `z = τ` (`H₂` and `P_S`). They are built here on the
strip `0 < Re τ < 1`, `Im τ > 11/10`, where no orbit point of `τ` meets the contour. -/

section StripFamily

/-- The open strip `0 < Re τ < 1`, `Im τ > 11/10`. -/
private def hiStrip : Set ℂ := {w | 11 / 10 < w.im ∧ 0 < w.re ∧ w.re < 1}

/-- A kernel `K(τ, z)` for the height-`1` operator on the strip: holomorphic in `z` and in `τ`
off the `SL(2, ℤ)`-orbit, with ray and line bounds uniform on boxes of the strip. Its
`S`-transformed partner is `g₃(τ, z) = c z² K(τ, S•z)`. -/
private structure StripKer where
  /-- The kernel. -/
  K : ℍ → ℍ → ℂ
  /-- The constant of the `S`-transformed partner. -/
  c : ℂ
  diff_z : ∀ {τ z : ℍ}, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
    DifferentiableAt ℂ (fun w => K τ (ofComplex w)) (z : ℂ)
  diff_tau : ∀ {τ z : ℍ}, (∀ γ : SL(2, ℤ), z ≠ γ • τ) →
    DifferentiableAt ℂ (fun w => K (ofComplex w) z) (τ : ℂ)
  ray_bd : ∀ {a b T : ℝ}, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b →
    11 / 10 ≤ τ.im → τ.im ≤ T → ∀ (t : ℝ) (ht : 0 < t), 1 < t →
      ‖K τ (imPt t ht)‖ ≤ C * Real.exp (-π * t)
  line_bd : ∀ {a b T : ℝ}, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b →
    11 / 10 ≤ τ.im → τ.im ≤ T → ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ‖K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C

/-- The `S`-transformed partner `g₃(τ, z) = c z² K(τ, S•z)`. -/
private def StripKer.g3 (k : StripKer) (τ z : ℍ) : ℂ :=
  k.c * (z : ℂ) ^ 2 * k.K τ (ModularGroup.S • z)

private lemma strip_re_ne_int {τ : ℍ} (h0 : 0 < τ.re) (h1 : τ.re < 1) : ∀ m : ℤ, τ.re ≠ m := by
  intro m hm
  have h0' : (0 : ℤ) < m := by exact_mod_cast hm ▸ h0
  have h1' : m < 1 := by exact_mod_cast hm ▸ h1
  omega

private lemma StripKer.differentiableAt_K_S_z (k : StripKer) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => k.K τ (ModularGroup.S • ofComplex w)) (z : ℂ) := by
  have hw : (z : ℂ) ∈ upperHalfPlaneSet := z.im_pos
  have hw_ne : (z : ℂ) ≠ 0 := z.ne_zero
  have hev : (fun u => k.K τ (ModularGroup.S • ofComplex u)) =ᶠ[𝓝 (z : ℂ)]
      ((fun u => k.K τ (ofComplex u)) ∘ fun u : ℂ => (-u)⁻¹) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    simp only [Function.comp_apply, S_ofComplex_eq' hu]
  have hSz : (((ModularGroup.S • z : ℍ)) : ℂ) = (-(z : ℂ))⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
  have h1 : DifferentiableAt ℂ (fun u => k.K τ (ofComplex u)) (-(z : ℂ))⁻¹ :=
    hSz ▸ k.diff_z hdisj
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (-u)⁻¹) (z : ℂ) :=
    (differentiableAt_id.neg).inv (neg_ne_zero.mpr hw_ne)
  exact (h1.comp (z : ℂ) h2).congr_of_eventuallyEq hev

private lemma StripKer.differentiableAt_g3_z (k : StripKer) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => k.g3 τ (ofComplex w)) (z : ℂ) := by
  have hw : (z : ℂ) ∈ upperHalfPlaneSet := z.im_pos
  have hev : (fun w => k.g3 τ (ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      (fun w => k.c * w ^ 2 * k.K τ (ModularGroup.S • ofComplex w)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with u hu
    rw [StripKer.g3, UpperHalfPlane.ofComplex_apply_of_im_pos hu]
  exact (((differentiableAt_const _).mul (differentiableAt_id.pow 2)).mul
    (k.differentiableAt_K_S_z hdisj)).congr_of_eventuallyEq hev

private lemma StripKer.differentiableAt_g3_tau (k : StripKer) {τ z : ℍ}
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => k.g3 (ofComplex w) z) (τ : ℂ) :=
  show DifferentiableAt ℂ (fun w => k.c * (z : ℂ) ^ 2 * k.K (ofComplex w) (ModularGroup.S • z))
    (τ : ℂ) from (differentiableAt_const _).mul (k.diff_tau hdisj)

private lemma StripKer.aestronglyMeasurable_ray (k : StripKer) {τ : ℍ} (him : 11 / 10 ≤ τ.im)
    (hre : ∀ m : ℤ, τ.re ≠ m) :
    AEStronglyMeasurable (fun u : ℝ => k.K τ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi 1)) := by
  refine aestronglyMeasurable_Ioi_of_continuousOn_diff (t₀ := 0) fun u hu => ?_
  have hu1 : 1 < u := hu.1
  have hd := k.diff_z (imPt_orbit_disjoint_of_re (τ := τ) (by linarith) hre
    (by linarith : (0 : ℝ) < u) hu1)
  simp only [CKMRVContourTools.coe_imPt] at hd
  exact (hd.continuousAt.comp_of_eq
    (continuous_const.mul Complex.continuous_ofReal).continuousAt rfl).continuousWithinAt

private lemma StripKer.aestronglyMeasurable_g3_line_one (k : StripKer) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) :
    AEStronglyMeasurable (fun x : ℝ => k.g3 τ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)) := by
  refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun x => ?_)
  let z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hd := k.differentiableAt_g3_z (τ := τ) (z := z)
    (S_line_one_orbit_disjoint him (by simp [z]))
  exact hd.continuousAt.comp_of_eq
    ((Complex.continuous_ofReal.add continuous_const).continuousAt) rfl

private lemma StripKer.norm_g3_line_le (k : StripKer) {τ : ℍ} {C x : ℝ} (hx1 : -1 ≤ x)
    (hx2 : x ≤ 1)
    (hK : ‖k.K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C) :
    ‖k.g3 τ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ 2 * ‖k.c‖ * C := by
  have hz : ‖((ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) : ℍ) : ℂ)‖ ^ 2 ≤ 2 := by
    rw [ofComplex_line one_pos]
    change ‖(x : ℂ) + ((1 : ℝ) : ℂ) * I‖ ^ 2 ≤ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith
  rw [StripKer.g3, norm_mul, norm_mul, norm_pow]
  calc ‖k.c‖ * ‖((ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) : ℍ) : ℂ)‖ ^ 2 *
        ‖k.K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ ‖k.c‖ * 2 * C := by
        gcongr
    _ = 2 * ‖k.c‖ * C := by ring

/-- The height-`1` rectangular Schwartz function of a strip kernel, for `τ` in the strip. -/
private lemma StripKer.exists_schwartz (k : StripKer) (s : Sector) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) (h0 : 0 < τ.re) (h1 : τ.re < 1) :
    ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectVal s 1 (k.K τ) (k.g3 τ) (‖x‖ ^ 2)) ∧ Radial f := by
  obtain ⟨C₁, hC₁, hr⟩ := k.ray_bd (a := τ.re) (b := τ.re) (T := τ.im) h0 h1
  obtain ⟨C₂, hC₂, hl⟩ := k.line_bd (a := τ.re) (b := τ.re) (T := τ.im) h0 h1
  have hre := strip_re_ne_int h0 h1
  have hmin : min (1 : ℝ)⁻¹ 1 = 1 := by norm_num
  obtain ⟨f, hf, hrad, -⟩ := exists_schwartzMap_Trect s (Y := 1)
    (C := max C₁ (2 * ‖k.c‖ * C₂)) one_pos (le_max_of_le_left hC₁.le) (φ := k.K τ)
    (g3 := k.g3 τ)
    (by rw [hmin]; exact k.aestronglyMeasurable_ray him hre)
    (by
      rw [hmin]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu1
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      refine (hr τ le_rfl le_rfl him le_rfl u hu0 hu1).trans ?_
      gcongr; exact le_max_left _ _)
    (k.aestronglyMeasurable_g3_line_one him)
    (fun x hx => (k.norm_g3_line_le hx.1 hx.2
      (hl τ le_rfl le_rfl him le_rfl x hx.1 hx.2)).trans (le_max_right _ _))
  exact ⟨f, hf, hrad⟩

/-- The height-`1` Schwartz family of a strip kernel: the rectangular operator for `τ` with
`Im τ ≥ 11/10`, `0 < Re τ < 1`, and `0` elsewhere. -/
private def StripKer.hiT (k : StripKer) (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if h : 11 / 10 ≤ τ.im ∧ 0 < τ.re ∧ τ.re < 1 then
    (k.exists_schwartz s (τ := ofComplex τ)
      (by rw [(ofComplex_re_im (by linarith [h.1])).2]; exact h.1)
      (by rw [(ofComplex_re_im (by linarith [h.1])).1]; exact h.2.1)
      (by rw [(ofComplex_re_im (by linarith [h.1])).1]; exact h.2.2)).choose
  else 0

private lemma StripKer.hiT_apply (k : StripKer) (s : Sector) {τ : ℂ}
    (h : 11 / 10 ≤ τ.im ∧ 0 < τ.re ∧ τ.re < 1) (x : E8) :
    k.hiT s τ x = TrectVal s 1 (k.K (ofComplex τ)) (k.g3 (ofComplex τ)) (‖x‖ ^ 2) := by
  unfold StripKer.hiT
  split_ifs with h'
  · generalize_proofs hh
    exact hh.choose_spec.1 x
  · exact absurd h h'

private lemma StripKer.hiT_radial (k : StripKer) (s : Sector) {τ : ℂ}
    (h : 11 / 10 ≤ τ.im ∧ 0 < τ.re ∧ τ.re < 1) : Radial (k.hiT s τ) := by
  unfold StripKer.hiT
  split_ifs with h'
  · generalize_proofs hh
    exact hh.choose_spec.2
  · exact absurd h h'

/-- Every point of `hiStrip` has a ball inside a box `[a, b] × (11/10, T]` of the strip. -/
private lemma exists_box_of_mem_hiStrip {w₀ : ℂ} (hw₀ : w₀ ∈ hiStrip) :
    ∃ r a b T : ℝ, 0 < r ∧ 0 < a ∧ b < 1 ∧ ∀ w ∈ Metric.ball w₀ (2 * r),
      a ≤ w.re ∧ w.re ≤ b ∧ 11 / 10 < w.im ∧ w.im ≤ T := by
  obtain ⟨h1, h2, h3⟩ := hw₀
  set r := min (min (w₀.re / 4) ((1 - w₀.re) / 4)) ((w₀.im - 11 / 10) / 4) with hr
  have r1 : r ≤ w₀.re / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r ≤ (1 - w₀.re) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r ≤ (w₀.im - 11 / 10) / 4 := min_le_right _ _
  have r0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  refine ⟨r, w₀.re / 2, (1 + w₀.re) / 2, w₀.im + 1, r0, by linarith, by linarith,
    fun w hw => ?_⟩
  have hd : ‖w - w₀‖ < 2 * r := by rwa [Metric.mem_ball, Complex.dist_eq] at hw
  have hre : |w.re - w₀.re| < 2 * r := by
    have := Complex.abs_re_le_norm (w - w₀); rw [Complex.sub_re] at this; linarith
  have him : |w.im - w₀.im| < 2 * r := by
    have := Complex.abs_im_le_norm (w - w₀); rw [Complex.sub_im] at this; linarith
  obtain ⟨a1, a2⟩ := abs_lt.mp hre
  obtain ⟨b1, b2⟩ := abs_lt.mp him
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Holomorphy of the strip family on `hiStrip`, at the level of every `iteratedFDeriv`
evaluation. -/
private lemma StripKer.differentiableAt_hiT (k : StripKer) (s : Sector) {w₀ : ℂ}
    (hw₀ : w₀ ∈ hiStrip) (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (k.hiT s w) x v) w₀ := by
  obtain ⟨r, a, b, T, hr, ha, hb, hbox⟩ := exists_box_of_mem_hiStrip hw₀
  obtain ⟨C₁, hC₁, h₁⟩ := k.ray_bd (T := T) ha hb
  obtain ⟨C₂, hC₂, h₂⟩ := k.line_bd (T := T) ha hb
  have hmin : min (1 : ℝ)⁻¹ 1 = 1 := by norm_num
  have hof_coe : ∀ w ∈ Metric.ball w₀ (2 * r), ((ofComplex w : ℍ) : ℂ) = w := by
    intro w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [(hbox w hw).2.2.1])]
  have hτ : ∀ w ∈ Metric.ball w₀ (2 * r),
      a ≤ (ofComplex w).re ∧ (ofComplex w).re ≤ b ∧ 11 / 10 ≤ (ofComplex w).im ∧
        (ofComplex w).im ≤ T ∧ (∀ m : ℤ, (ofComplex w).re ≠ m) := by
    intro w hw
    obtain ⟨e1, e2, e3, e4⟩ := hbox w hw
    obtain ⟨hre, him⟩ := ofComplex_re_im (τ := w) (by linarith)
    rw [hre, him]
    exact ⟨e1, e2, e3.le, e4, strip_re_ne_int (τ := ofComplex w) (by rw [hre]; linarith)
      (by rw [hre]; linarith) |> fun h m hm => h m (by rw [hre]; exact hm)⟩
  have hS : ∀ w ∈ Metric.ball w₀ (2 * r), 11 / 10 ≤ w.im ∧ 0 < w.re ∧ w.re < 1 := by
    intro w hw
    obtain ⟨e1, e2, e3, e4⟩ := hbox w hw
    exact ⟨e3.le, by linarith, by linarith⟩
  refine differentiableAt_Trect_deriv s (Y := 1) (C := max C₁ (2 * ‖k.c‖ * C₂)) (r := r)
    one_pos (le_max_of_le_left hC₁.le) hr (w₀ := w₀)
    (φ := fun w => k.K (ofComplex w)) (g3 := fun w => k.g3 (ofComplex w))
    (F := k.hiT s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ q x v
  · intro w hw y
    exact k.hiT_apply s (hS w hw) y
  · intro w hw
    rw [hmin]; exact k.aestronglyMeasurable_ray (hτ w hw).2.2.1 (hτ w hw).2.2.2.2
  · intro u hu w hw
    rw [hmin] at hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    have hd := k.diff_tau (τ := ofComplex w) (z := imPt u hu0)
      (imPt_orbit_disjoint_of_re (by linarith [(hτ w hw).2.2.1]) (hτ w hw).2.2.2.2 hu0 hu)
    rw [hof_coe w hw, ofComplex_I_mul hu0] at *
    exact hd.differentiableWithinAt
  · intro w hw u hu
    rw [hmin] at hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    obtain ⟨e1, e2, e3, e4, -⟩ := hτ w hw
    rw [ofComplex_I_mul hu0]
    refine (h₁ _ e1 e2 e3 e4 u hu0 hu).trans ?_
    gcongr; exact le_max_left _ _
  · intro w hw
    exact k.aestronglyMeasurable_g3_line_one (hτ w hw).2.2.1
  · intro y _ w hw
    let z : ℍ := ⟨(y : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
    have hd := k.differentiableAt_g3_tau (τ := ofComplex w) (z := z)
      (S_line_one_orbit_disjoint (hτ w hw).2.2.1 (by simp [z]))
    rw [hof_coe w hw] at hd
    rw [ofComplex_line one_pos]
    exact hd.differentiableWithinAt
  · intro w hw y hy
    obtain ⟨e1, e2, e3, e4, -⟩ := hτ w hw
    exact (k.norm_g3_line_le hy.1 hy.2 (h₂ _ e1 e2 e3 e4 y hy.1 hy.2)).trans
      (le_max_right _ _)

/-! #### The `H₂` instance -/

private lemma H2_num_le {τ : ℍ} (hτ : 1 / 2 ≤ τ.im) :
    ‖E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ‖ ≤
      (400 ^ 2 * 800 * 2 ^ 40) * Real.exp (2 * π * τ.im) := by
  obtain ⟨-, b4, b6⟩ := norm_E2_E₄_E₆_le_of_half_le hτ
  have hΔ := (norm_discriminant_bounds_of_half_le hτ).1
  have hΔpos : 0 < (1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * τ.im) := by positivity
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (hΔpos.trans_le hΔ)]
  have he : Real.exp (2 * π * τ.im) * Real.exp (-2 * π * τ.im) = 1 := by
    rw [← Real.exp_add, show 2 * π * τ.im + -2 * π * τ.im = 0 by ring, Real.exp_zero]
  calc ‖E₄ τ‖ ^ 2 * ‖E₆ τ‖ ≤ 400 ^ 2 * 800 := by gcongr
    _ = (400 ^ 2 * 800 * 2 ^ 40) * Real.exp (2 * π * τ.im) *
          ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * τ.im)) := by
        rw [show (400 ^ 2 * 800 * 2 ^ 40 : ℝ) * Real.exp (2 * π * τ.im) *
            ((1 / (2 : ℝ) ^ 40) * Real.exp (-2 * π * τ.im)) =
            (400 ^ 2 * 800) * (Real.exp (2 * π * τ.im) * Real.exp (-2 * π * τ.im)) by ring,
          he, mul_one]
    _ ≤ (400 ^ 2 * 800 * 2 ^ 40) * Real.exp (2 * π * τ.im) *
          ‖ModularForm.discriminant τ‖ := by gcongr

private lemma H2_norm_mul_den {c : ℝ} (hc : 0 < c) {τ z : ℍ} (hτ : 1 / 2 ≤ τ.im)
    (hD : DenomLowerBound c τ z) :
    ‖H2 τ z‖ * (c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))) ≤
      (400 ^ 2 * 800 * 2 ^ 40) * Real.exp (2 * π * τ.im) := by
  have hden := hD.1
  have hpos : 0 < c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)) := by positivity
  have hne : jInv τ - jInv z ≠ 0 := fun h => by
    rw [h, norm_zero] at hden; linarith
  calc ‖H2 τ z‖ * (c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im)))
      ≤ ‖H2 τ z‖ * ‖jInv τ - jInv z‖ := by gcongr
    _ = ‖E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ‖ := by
        rw [H2, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
    _ ≤ _ := H2_num_le hτ

private lemma H2_orbit_disjoint_ray {τ z : ℍ} (him : 11 / 10 ≤ τ.im)
    (hre : ∀ m : ℤ, τ.re ≠ m) (hz0 : z.re = 0) (hz1 : 1 ≤ z.im) (γ : SL(2, ℤ)) :
    z ≠ γ • τ := by
  rcases lt_or_ge z.im (11 / 10) with h | h
  · exact orbit_disjoint_of_im_between_hi him (by linarith) h γ
  · have hz : z = imPt z.im z.im_pos :=
      UpperHalfPlane.ext (by
        apply Complex.ext <;> simp [hz0])
    rw [hz]
    exact imPt_orbit_disjoint_of_re (by linarith) hre z.im_pos (by linarith) γ

private lemma H2_ray_bd {a b T : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → ‖H2 τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  set δ₀ : ℝ := min (min a (1 - b)) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min ha (by linarith)) (by norm_num)
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_on_strips (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (a₂ := 0) (b₂ := 0) (y₂ := 1) (δ₀ := δ₀) (by norm_num) (by norm_num) hδ₀ (min_le_right _ _)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 γ =>
      H2_orbit_disjoint_ray hy1 (strip_re_ne_int (by linarith) (by linarith))
        (le_antisymm hb2 ha2) hy2 γ)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 m => by
      have hz : z.re = 0 := le_antisymm hb2 ha2
      rw [hz, zero_sub]
      have e1 : δ₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
      have e2 : δ₀ ≤ 1 - b := (min_le_left _ _).trans (min_le_right _ _)
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_neg (by linarith)]; linarith
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [abs_of_pos (by linarith)]; linarith)
  set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40
  refine ⟨M * Real.exp (2 * π * T) / c, by positivity, fun τ hre1 hre2 him1 him2 t ht ht1 => ?_⟩
  have key := H2_norm_mul_den hc (by linarith : (1 : ℝ) / 2 ≤ τ.im)
    (hD τ (imPt t ht) hre1 hre2 him1 (by simp) (by simp) (by simp; linarith))
  simp only [imPt_im] at key
  have hT : Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * T) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h2t : Real.exp (-π * t) * Real.exp (2 * π * t) ≥ 1 := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hH := norm_nonneg (H2 τ (imPt t ht))
  have k0 : 0 ≤ ‖H2 τ (imPt t ht)‖ * c * Real.exp (2 * π * τ.im) := by positivity
  have k1 : ‖H2 τ (imPt t ht)‖ * c * Real.exp (2 * π * t) ≤ M * Real.exp (2 * π * T) := by
    nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ M)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖H2 τ (imPt t ht)‖ * c
      ≤ ‖H2 τ (imPt t ht)‖ * c * (Real.exp (-π * t) * Real.exp (2 * π * t)) :=
        le_mul_of_one_le_right (by positivity) h2t
    _ = Real.exp (-π * t) * (‖H2 τ (imPt t ht)‖ * c * Real.exp (2 * π * t)) := by ring
    _ ≤ Real.exp (-π * t) * (M * Real.exp (2 * π * T)) := by gcongr
    _ = M * Real.exp (2 * π * T) * Real.exp (-π * t) := by ring

private lemma H2_line_bd {a b T : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖H2 τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := boxSet (-1) 1 1 1) (by norm_num) (isCompact_boxSet one_pos)
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ _ _ hy z hz γ =>
      orbit_disjoint_of_im_between_hi hy (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]) γ)
  set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40
  refine ⟨M / c, by positivity, fun τ hre1 hre2 him1 _ x hx1 hx2 => ?_⟩
  rw [H2_z_S_smul, ofComplex_line one_pos]
  set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hzre : z.re = x := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
  have hzim : z.im = 1 := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
  have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
  have key := H2_norm_mul_den hc (by linarith : (1 : ℝ) / 2 ≤ τ.im)
    (hD τ hre1 hre2 him1 z hz)
  have hexp_pos := Real.exp_pos (2 * π * τ.im)
  have k0 : 0 ≤ ‖H2 τ z‖ * c * Real.exp (2 * π * z.im) := by positivity
  have k1 : ‖H2 τ z‖ * c * Real.exp (2 * π * τ.im) ≤ M * Real.exp (2 * π * τ.im) := by
    nlinarith
  rw [le_div_iff₀ hc]
  exact le_of_mul_le_mul_right k1 hexp_pos

private lemma H2_diff_z {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => H2 τ (ofComplex w)) (z : ℂ) := by
  have hzU : upperHalfPlaneSet ∈ 𝓝 (z : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds z.im_pos
  have hj_ne : jInv τ - jInv z ≠ 0 := fun h => by
    obtain ⟨γ, hγ⟩ := (jInv_eq_iff z τ).mp (sub_eq_zero.mp h).symm
    exact hdisj γ hγ
  have hj : DifferentiableAt ℂ (jInv ∘ ofComplex) (z : ℂ) :=
    differentiableOn_jInv.differentiableAt hzU
  have hd_j : DifferentiableAt ℂ (fun w => jInv τ - jInv (ofComplex w)) (z : ℂ) :=
    hj.const_sub (jInv τ)
  have hj_ne' : jInv τ - jInv (ofComplex (z : ℂ)) ≠ 0 := by simpa using hj_ne
  have hc := (differentiableAt_const (E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ) :
    DifferentiableAt ℂ (fun _ : ℂ => E₄ τ ^ 2 * E₆ τ / ModularForm.discriminant τ) (z : ℂ))
  exact hc.div hd_j hj_ne'

private lemma H2_diff_tau {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => H2 (ofComplex w) z) (τ : ℂ) := by
  have hτU : upperHalfPlaneSet ∈ 𝓝 (τ : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hj_ne : jInv τ - jInv z ≠ 0 := fun h => by
    obtain ⟨γ, hγ⟩ := (jInv_eq_iff z τ).mp (sub_eq_zero.mp h).symm
    exact hdisj γ hγ
  have hd_j : DifferentiableAt ℂ (fun w => jInv (ofComplex w) - jInv z) (τ : ℂ) :=
    (differentiableOn_jInv.differentiableAt hτU).sub (differentiableAt_const _)
  have hj_ne' : jInv (ofComplex (τ : ℂ)) - jInv z ≠ 0 := by simpa using hj_ne
  have hd_E4 := differentiableOn_E₄.differentiableAt hτU
  have hd_E6 := differentiableOn_E₆.differentiableAt hτU
  have hd_Δ := differentiableOn_discriminant.differentiableAt hτU
  have hΔ_ne : ModularForm.discriminant (ofComplex (τ : ℂ)) ≠ 0 := by
    simpa using ModularForm.discriminant_ne_zero τ
  exact (((hd_E4.pow 2).mul hd_E6).div hd_Δ hΔ_ne).div hd_j hj_ne'

/-- `H₂` as a strip kernel; its `S`-partner is `z² H₂(τ, S•z) = z² H₂(τ, z)`. -/
private def h2StripKer : StripKer where
  K := H2
  c := 1
  diff_z := H2_diff_z
  diff_tau := H2_diff_tau
  ray_bd := H2_ray_bd
  line_bd := H2_line_bd

/-! #### The `P_S` instance -/

private lemma PS_bound_core {CI c : ℝ} (hc : 0 < c) (hCI : 0 < CI)
    (hpsiI : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI z‖ ≤ CI * Real.exp (-π * z.im))
    {τ z : ℍ} (hτ : 1 / 2 ≤ τ.im) (hz : 1 / 2 ≤ z.im) (hD : DenomLowerBound c τ z) :
    ‖PS τ z‖ * (c * Real.exp (-2 * π * τ.im)) ≤
      (16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) *
        Real.exp (-π * τ.im) * Real.exp (-π * z.im) := by
  obtain ⟨-, -, hD3⟩ := hD
  have hKS1_ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • z) := fun heq => by
    rw [heq, sub_self, zero_mul, norm_zero] at hD3
    linarith [mul_pos hc (add_pos (Real.exp_pos (-2 * π * τ.im)) (Real.exp_pos (-2 * π * z.im)))]
  have hKS2_ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) := fun heq => by
    rw [heq, sub_self, mul_zero, norm_zero] at hD3
    linarith [mul_pos hc (add_pos (Real.exp_pos (-2 * π * τ.im)) (Real.exp_pos (-2 * π * z.im)))]
  rw [PS_eq_cusp_factor τ z hKS1_ne hKS2_ne, norm_div, norm_mul]
  have h3τ : ‖theta3 τ ^ 4‖ ≤ 16 := by
    have h3 := (norm_theta3_bounds_of_half_le hτ).2
    rw [norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have h2τ := (norm_theta2_pow_four_bounds_of_half_le hτ).2
  have hKτS := (norm_K2_S_bounds_of_half_le hτ).2.1
  obtain ⟨hQA, hQB⟩ := norm_thetaQA_thetaQB_le_of_half_le hz
  obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz
  have hI := hpsiI z hz
  have heτ1 : Real.exp (-π * τ.im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, τ.im_pos])
  have hnum : ‖psiI z * K2 (ModularGroup.S • τ) -
      (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
        thetaQB z * K2 (ModularGroup.S • z))‖ ≤
      (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im) := by
    have ht1 := norm_sub_le (psiI z * K2 (ModularGroup.S • τ))
      (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - thetaQB z * K2 (ModularGroup.S • z))
    have ht2 := norm_sub_le (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
      (thetaQB z * K2 (ModularGroup.S • z))
    rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
    have hm1 : ‖psiI z‖ * ‖K2 (ModularGroup.S • τ)‖ ≤
        (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) := by gcongr
    have hm1' : (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) ≤
        CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by
      calc (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im))
          = CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) * Real.exp (-π * τ.im) := by ring
        _ ≤ CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) * 1 := by gcongr
        _ = CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by ring
    have hm2 : ‖thetaQA z‖ * ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤
        (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
    have hm3 : ‖thetaQB z‖ * ‖K2 (ModularGroup.S • z)‖ ≤
        (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
    linarith only [ht1, ht2, hm1, hm1', hm2, hm3]
  have h32 : ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ ≤ 16 * 81 * Real.exp (-π * τ.im) := by
    rw [norm_mul]
    calc ‖theta3 τ ^ 4‖ * ‖theta2 τ ^ 4‖ ≤ 16 * (81 * Real.exp (-π * τ.im)) := by gcongr
      _ = 16 * 81 * Real.exp (-π * τ.im) := by ring
  have hd_ge : c * Real.exp (-2 * π * τ.im) ≤
      ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
        (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ := by
    have hpos_ez : 0 < c * Real.exp (-2 * π * z.im) := mul_pos hc (Real.exp_pos _)
    linarith only [hD3, hpos_ez]
  have hd_pos : 0 < ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
        (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ :=
    lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hd_ge
  calc ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ *
        ‖psiI z * K2 (ModularGroup.S • τ) -
          (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
            thetaQB z * K2 (ModularGroup.S • z))‖ /
        ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
          (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ *
        (c * Real.exp (-2 * π * τ.im))
      ≤ ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ *
        ‖psiI z * K2 (ModularGroup.S • τ) -
          (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
            thetaQB z * K2 (ModularGroup.S • z))‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
        exact mul_le_mul_of_nonneg_left hd_ge (by positivity)
    _ ≤ (16 * 81 * Real.exp (-π * τ.im)) *
          ((CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im)) := by
        gcongr
    _ = (16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) *
          Real.exp (-π * τ.im) * Real.exp (-π * z.im) := by ring

private lemma exists_denom_ray {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → DenomLowerBound c τ (imPt t ht) := by
  set δ₀ : ℝ := min (min a (1 - b)) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min ha (by linarith)) (by norm_num)
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_on_strips (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (a₂ := 0) (b₂ := 0) (y₂ := 1) (δ₀ := δ₀) (by norm_num) (by norm_num) hδ₀ (min_le_right _ _)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 γ =>
      H2_orbit_disjoint_ray hy1 (strip_re_ne_int (by linarith) (by linarith))
        (le_antisymm hb2 ha2) hy2 γ)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 m => by
      have hz : z.re = 0 := le_antisymm hb2 ha2
      rw [hz, zero_sub]
      have e1 : δ₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
      have e2 : δ₀ ≤ 1 - b := (min_le_left _ _).trans (min_le_right _ _)
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_neg (by linarith)]; linarith
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [abs_of_pos (by linarith)]; linarith)
  exact ⟨c, hc, fun τ h1 h2 h3 t ht ht1 => hD τ _ h1 h2 h3 (by simp) (by simp) (by simp; linarith)⟩

private lemma PS_ray_bd {a b T : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ (t : ℝ) (ht : 0 < t), 1 < t → ‖PS τ (imPt t ht)‖ ≤ C * Real.exp (-π * t) := by
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨c, hc, hD⟩ := exists_denom_ray ha hb
  set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)
  have hN : 0 < N := by positivity
  refine ⟨N * Real.exp (π * T) / c, by positivity, fun τ h1 h2 h3 h4 t ht ht1 => ?_⟩
  have key := PS_bound_core hc hCI hpsiI (by linarith : (1 : ℝ) / 2 ≤ τ.im)
    (by simp; linarith : (1 : ℝ) / 2 ≤ (imPt t ht).im) (hD τ h1 h2 h3 t ht ht1)
  simp only [imPt_im] at key
  have e1 : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) := by
    rw [← Real.exp_add]; congr 1; ring
  have hT : Real.exp (π * τ.im) ≤ Real.exp (π * T) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖PS τ (imPt t ht)‖ * c
      = ‖PS τ (imPt t ht)‖ * (c * Real.exp (-2 * π * τ.im)) * Real.exp (2 * π * τ.im) := by
        rw [mul_assoc, mul_assoc, e1, mul_one]
    _ ≤ N * Real.exp (-π * τ.im) * Real.exp (-π * t) * Real.exp (2 * π * τ.im) := by gcongr
    _ = N * (Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im)) * Real.exp (-π * t) := by ring
    _ ≤ N * Real.exp (π * T) * Real.exp (-π * t) := by rw [e2]; gcongr

private lemma continuous_S_smul' : Continuous (fun z : ℍ => ModularGroup.S • z) :=
  continuous_const_smul (ModularGroup.S : GL (Fin 2) ℝ)

private lemma PS_line_bd {a b T : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖PS τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  have hSim : ∀ z ∈ boxSet (-1) 1 1 1, 1 / 2 ≤ (ModularGroup.S • z).im := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have hzim : z.im = 1 := le_antisymm h4 h3
    rw [← UpperHalfPlane.coe_im, coe_S_smul, (neg_inv_re_im _).2, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re, hzim]
    have : z.re ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := (fun z : ℍ => ModularGroup.S • z) '' boxSet (-1) 1 1 1) (by norm_num)
    ((isCompact_boxSet one_pos).image continuous_S_smul')
    (fun z ⟨w, hw, hwz⟩ => hwz ▸ hSim w hw)
    (fun τ _ _ hy z ⟨w, hw, hwz⟩ γ => hwz ▸
      S_line_one_orbit_disjoint hy (le_antisymm hw.2.2.2 hw.2.2.1) γ)
  set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)
  have hN : 0 < N := by positivity
  refine ⟨N * Real.exp (π * T) / c, by positivity, fun τ h1 h2 h3 h4 x hx1 hx2 => ?_⟩
  rw [ofComplex_line one_pos]
  set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hzre : z.re = x := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
  have hzim : z.im = 1 := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
  have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
  have key := PS_bound_core hc hCI hpsiI (by linarith : (1 : ℝ) / 2 ≤ τ.im) (hSim z hz)
    (hD τ h1 h2 h3 _ ⟨z, hz, rfl⟩)
  have e1 : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) := by
    rw [← Real.exp_add]; congr 1; ring
  have hT : Real.exp (π * τ.im) ≤ Real.exp (π * T) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hz1 : Real.exp (-π * (ModularGroup.S • z).im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, (ModularGroup.S • z).im_pos])
  rw [le_div_iff₀ hc]
  calc ‖PS τ (ModularGroup.S • z)‖ * c
      = ‖PS τ (ModularGroup.S • z)‖ * (c * Real.exp (-2 * π * τ.im)) *
          Real.exp (2 * π * τ.im) := by
        rw [mul_assoc, mul_assoc, e1, mul_one]
    _ ≤ N * Real.exp (-π * τ.im) * Real.exp (-π * (ModularGroup.S • z).im) *
          Real.exp (2 * π * τ.im) := by gcongr
    _ = N * (Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im)) *
          Real.exp (-π * (ModularGroup.S • z).im) := by ring
    _ ≤ N * Real.exp (π * T) * 1 := by rw [e2]; gcongr
    _ = N * Real.exp (π * T) := mul_one _

private lemma PS_eq_BMinus (τ z : ℍ) :
    PS τ z = ((τ : ℂ) ^ 4)⁻¹ * ((π / (2 * I)) * BMinusKer (ModularGroup.S • τ) z) := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : (π / (2 * I)) * ((2 * I / π) * Fb (ModularGroup.S • τ) z) =
      Fb (ModularGroup.S • τ) z := by field_simp
  unfold BMinusKer P0
  rw [h]; rfl

private lemma orbit_disjoint_S {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    ∀ γ : SL(2, ℤ), z ≠ γ • (ModularGroup.S • τ) := fun γ h =>
  hdisj (γ * ModularGroup.S) (by rw [mul_smul]; exact h)

private lemma PS_diff_z {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => PS τ (ofComplex w)) (z : ℂ) := by
  have hB := (differentiableAt_kernels_z_of_orbit_disjoint (orbit_disjoint_S hdisj)).2.2.2.2.1
  have hc := (differentiableAt_const (((τ : ℂ) ^ 4)⁻¹ * (π / (2 * I))) :
    DifferentiableAt ℂ (fun _ : ℂ => ((τ : ℂ) ^ 4)⁻¹ * (π / (2 * I))) (z : ℂ))
  have heq : (fun w => PS τ (ofComplex w)) =
      fun w => ((τ : ℂ) ^ 4)⁻¹ * (π / (2 * I)) * BMinusKer (ModularGroup.S • τ) (ofComplex w) :=
    funext fun w => by rw [PS_eq_BMinus, mul_assoc]
  rw [heq]
  exact hc.mul hB

private lemma PS_diff_tau {τ z : ℍ} (hdisj : ∀ γ : SL(2, ℤ), z ≠ γ • τ) :
    DifferentiableAt ℂ (fun w => PS (ofComplex w) z) (τ : ℂ) := by
  have hB : DifferentiableAt ℂ (fun u => BMinusKer (ofComplex u) z)
      ((ModularGroup.S • τ : ℍ) : ℂ) :=
    (differentiableAt_kernels_tau_of_orbit_disjoint (orbit_disjoint_S hdisj)).2.2.2.2.1
  have hτU : upperHalfPlaneSet ∈ 𝓝 (τ : ℂ) := isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hSτ : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
  have h2 : DifferentiableAt ℂ (fun u : ℂ => (-u)⁻¹) (τ : ℂ) :=
    (differentiableAt_id.neg).inv (neg_ne_zero.mpr hτ0)
  have hB' : DifferentiableAt ℂ (fun u => BMinusKer (ofComplex u) z) (-(τ : ℂ))⁻¹ := hSτ ▸ hB
  have hcomp : DifferentiableAt ℂ
      ((fun u => BMinusKer (ofComplex u) z) ∘ fun w : ℂ => (-w)⁻¹) (τ : ℂ) :=
    hB'.comp (τ : ℂ) h2
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (w ^ 4)⁻¹) (τ : ℂ) :=
    (differentiableAt_id.pow 4).inv (pow_ne_zero 4 hτ0)
  have hc := (differentiableAt_const (π / (2 * I)) :
    DifferentiableAt ℂ (fun _ : ℂ => π / (2 * I)) (τ : ℂ))
  have hev : (fun w => PS (ofComplex w) z) =ᶠ[𝓝 (τ : ℂ)]
      fun w => (w ^ 4)⁻¹ * ((π / (2 * I)) *
        ((fun u => BMinusKer (ofComplex u) z) ∘ fun w : ℂ => (-w)⁻¹) w) := by
    filter_upwards [hτU] with w hw
    rw [Function.comp_apply, PS_eq_BMinus, S_ofComplex_eq' hw]
    congr 2
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact (hpow.mul (hc.mul hcomp)).congr_of_eventuallyEq hev

/-- `P_S` as a strip kernel; its `S`-partner (minus sector) is `-z² P_S(τ, S•z)`. -/
private def psStripKer : StripKer where
  K := PS
  c := -1
  diff_z := PS_diff_z
  diff_tau := PS_diff_tau
  ray_bd := PS_ray_bd
  line_bd := PS_line_bd

/-! #### The `U₂` operator family on the strip -/

/-- The height-`1` operator of the kernel `τ⁻⁴ B_s(S•τ, ·) = u2Ker_s(τ, ·)` (Section 5B), assembled
on the strip from the `A`/`B` families and the strip families:
plus `τ² T₁(B₊) − (2i/π) τ T₁(A₊) + (2i/π) T₁(H₂)`, minus `(2i/π) T₁(P_S)`. -/
private def Sector.u2T : Sector → ℂ → 𝓢(E8, ℂ)
  | .plus => fun τ => (τ ^ 2) • Sector.plus.hiP .B τ +
      (-(2 * I / π) * τ) • Sector.plus.hiP .A τ + (2 * I / π) • h2StripKer.hiT .plus τ
  | .minus => fun τ => (2 * I / π) • psStripKer.hiT .minus τ

private lemma StripKer.schwartzHoloAt_hiT (k : StripKer) (s : Sector) {w₀ : ℂ}
    (hw₀ : w₀ ∈ hiStrip) : SchwartzHoloAt (k.hiT s) w₀ := fun q x v =>
  k.differentiableAt_hiT s hw₀ q x v

/-- `U₂`'s operator family is holomorphic on the strip. -/
private lemma Sector.schwartzHoloAt_u2T (s : Sector) {w₀ : ℂ} (hw₀ : w₀ ∈ hiStrip) :
    SchwartzHoloAt s.u2T w₀ := by
  have him : 11 / 10 < w₀.im := hw₀.1
  intro q x v
  cases s
  · simp only [Sector.u2T, iteratedFDeriv_schwartz_add, iteratedFDeriv_schwartz_smul]
    exact (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) w₀).mul
      (Sector.plus.differentiableAt_hiP (p := .B) (by decide) him q x v)).add
      ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => -(2 * I / π) * w) w₀).mul
      (Sector.plus.differentiableAt_hiP (p := .A) (by decide) him q x v))).add
      ((differentiableAt_const _).mul (h2StripKer.differentiableAt_hiT .plus hw₀ q x v))
  · simp only [Sector.u2T, iteratedFDeriv_schwartz_smul]
    exact (differentiableAt_const _).mul (psStripKer.differentiableAt_hiT .minus hw₀ q x v)

/-! #### Linearity of the height-`1` operator and `U₂`'s kernel form -/

/-- Integrability of the four pieces of the height-`Y` operator of `(φ, g3)` at `r2`. -/
private def TrectInt (Y : ℝ) (φ g3 : ℍ → ℂ) (r2 : ℝ) : Prop :=
  IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
    (Set.Ioi Y⁻¹) volume ∧
  IntegrableOn (fun t : ℝ => φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
    (Set.Ioi Y) volume ∧
  IntervalIntegrable (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
    cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) volume (-1) 0 ∧
  IntervalIntegrable (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
    cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) volume 0 1

private lemma TrectInt.const_mul {Y r2 : ℝ} {φ g : ℍ → ℂ} (h : TrectInt Y φ g r2) (c : ℂ) :
    TrectInt Y (fun z => c * φ z) (fun z => c * g z) r2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact IntegrableOn.congr_fun (h1.const_mul c) (fun u _ => by ring)
      measurableSet_Ioi
  · exact IntegrableOn.congr_fun (h2.const_mul c) (fun u _ => by ring)
      measurableSet_Ioi
  · convert h3.const_mul c using 1; funext u; ring
  · convert h4.const_mul c using 1; funext u; ring

private lemma TrectInt.add {Y r2 : ℝ} {φ₁ φ₂ g₁ g₂ : ℍ → ℂ} (h : TrectInt Y φ₁ g₁ r2)
    (h' : TrectInt Y φ₂ g₂ r2) :
    TrectInt Y (fun z => φ₁ z + φ₂ z) (fun z => g₁ z + g₂ z) r2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (h1.add h1').congr_fun (fun u _ => by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  · exact (h2.add h2').congr_fun (fun u _ => by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  · convert h3.add h3' using 1; funext u; ring
  · convert h4.add h4' using 1; funext u; ring

private lemma TrectVal_add (s : Sector) {Y r2 : ℝ} {φ₁ φ₂ g₁ g₂ : ℍ → ℂ}
    (h : TrectInt Y φ₁ g₁ r2) (h' : TrectInt Y φ₂ g₂ r2) :
    TrectVal s Y (fun z => φ₁ z + φ₂ z) (fun z => g₁ z + g₂ z) r2 =
      TrectVal s Y φ₁ g₁ r2 + TrectVal s Y φ₂ g₂ r2 := by
  have := TrectVal_add_mul s 1 r2 h.1 h'.1 h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 h.2.2.2 h'.2.2.2
  simpa only [one_mul] using this

private lemma TrectVal_const_mul (s : Sector) {Y : ℝ} (φ g : ℍ → ℂ) (c : ℂ) (r2 : ℝ) :
    TrectVal s Y (fun z => c * φ z) (fun z => c * g z) r2 = c * TrectVal s Y φ g r2 := by
  have eV : TvertVal s Y (fun z => c * φ z) r2 = c * TvertVal s Y φ r2 := by
    have h : ∀ u : ℝ, ((u : ℂ) ^ 4)⁻¹ * (c * φ (ofComplex (I * (u : ℂ)))) *
        cexp (-π * (r2 : ℂ) / (u : ℂ)) = c * (((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
        cexp (-π * (r2 : ℂ) / (u : ℂ))) := fun u => by ring
    simp only [TvertVal, h, integral_const_mul]; ring
  have eU : TupVal Y (fun z => c * φ z) r2 = c * TupVal Y φ r2 := by
    have h : ∀ t : ℝ, c * φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)) =
        c * (φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ))) := fun t => by ring
    simp only [TupVal, h, integral_const_mul]; ring
  have eL : ThorLVal Y (fun z => c * g z) r2 = c * ThorLVal Y g r2 := by
    have h : ∀ x : ℝ, c * g (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ)) =
        c * (g (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) := fun x => by ring
    simp only [ThorLVal, h, intervalIntegral.integral_const_mul]
  have eR : ThorRVal Y (fun z => c * g z) r2 = c * ThorRVal Y g r2 := by
    have h : ∀ x : ℝ, c * g (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ)) =
        c * (g (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + (Y : ℂ) * I) * (r2 : ℂ))) := fun x => by ring
    simp only [ThorRVal, h, intervalIntegral.integral_const_mul]; ring
  simp only [TrectVal, TraysVal, eV, eL, eR, eU]
  ring

/-- The `A`/`B` parts are integrable at height `1` for `Im τ ≥ 11/10`. -/
private lemma Sector.trectInt_kerP (s : Sector) {p : Part} (hp : p ≠ .F) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) {r2 : ℝ} (hr2 : 0 ≤ r2) :
    TrectInt 1 (s.kerP p τ) (s.g3P p τ) r2 := by
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_hi_on_ray_AB hp
  have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ τ.im :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hray := integrableOn_ray_integrands (C := C) hr2 (s.aestronglyMeasurable_kerP_ray p him) (by
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
    rw [ofComplex_I_mul hu0]
    exact hbd τ him u hu0 hu1 (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu))
  have hEc : Continuous fun x' : ℝ =>
      cexp (π * I * ((x' : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ)) := by fun_prop
  refine ⟨by simpa using hray.1, hray.2, ?_, ?_⟩
  · exact ((s.continuous_g3P_line_one p him
      (continuous_id.add continuous_const)).mul hEc).intervalIntegrable _ _
  · exact ((s.continuous_g3P_line_one p him
      (continuous_id.sub continuous_const)).mul hEc).intervalIntegrable _ _

private lemma StripKer.continuous_g3_line_one (k : StripKer) {τ : ℍ}
    (him : 11 / 10 ≤ τ.im) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : ℝ => k.g3 τ (ofComplex (((f x : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let z : ℍ := ⟨((f x : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hd := k.differentiableAt_g3_z (τ := τ) (z := z)
    (S_line_one_orbit_disjoint him (by simp [z]))
  exact hd.continuousAt.comp_of_eq
    ((Complex.continuous_ofReal.comp hf).add continuous_const).continuousAt rfl

/-- A strip kernel is integrable at height `1` on the closed strip. -/
private lemma StripKer.trectInt (k : StripKer) {τ : ℍ} (him : 11 / 10 ≤ τ.im) (h0 : 0 < τ.re)
    (h1 : τ.re < 1) {r2 : ℝ} (hr2 : 0 ≤ r2) : TrectInt 1 (k.K τ) (k.g3 τ) r2 := by
  obtain ⟨C, hC, hr⟩ := k.ray_bd (a := τ.re) (b := τ.re) (T := τ.im) h0 h1
  have hray := integrableOn_ray_integrands (C := C) hr2
    (k.aestronglyMeasurable_ray him (strip_re_ne_int h0 h1)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu1
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      exact hr τ le_rfl le_rfl him le_rfl u hu0 hu1)
  have hEc : Continuous fun x' : ℝ =>
      cexp (π * I * ((x' : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ)) := by fun_prop
  refine ⟨by simpa using hray.1, hray.2, ?_, ?_⟩
  · exact ((k.continuous_g3_line_one him
      (continuous_id.add continuous_const)).mul hEc).intervalIntegrable _ _
  · exact ((k.continuous_g3_line_one him
      (continuous_id.sub continuous_const)).mul hEc).intervalIntegrable _ _

/-- On the closed strip, `U₂`'s operator family is the height-`1` operator of the kernel
`u2Ker_s(τ, ·) = τ⁻⁴ B_s(S•τ, ·)` and its `S`-partner `sign · z² · u2Ker_s(τ, S•z)`. -/
private lemma Sector.u2T_apply (s : Sector) {τ : ℂ} (h : 11 / 10 ≤ τ.im ∧ 0 < τ.re ∧ τ.re < 1)
    (x : E8) :
    s.u2T τ x = TrectVal s 1 (s.u2Ker (ofComplex τ))
      (fun z => s.sign * (z : ℂ) ^ 2 * s.u2Ker (ofComplex τ) (ModularGroup.S • z)) (‖x‖ ^ 2) := by
  have h0 : 0 < τ.im := by linarith [h.1]
  have hc : ((ofComplex τ : ℍ) : ℂ) = τ := by rw [UpperHalfPlane.ofComplex_apply_of_im_pos h0]
  have hre := ofComplex_re_im h0
  have him' : 11 / 10 ≤ (ofComplex τ).im := by rw [hre.2]; exact h.1
  have hr0 : 0 < (ofComplex τ).re := by rw [hre.1]; exact h.2.1
  have hr1 : (ofComplex τ).re < 1 := by rw [hre.1]; exact h.2.2
  have hr2 : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
  set τ' : ℍ := ofComplex τ
  cases s
  · have iB := (Sector.plus.trectInt_kerP (p := .B) (by decide) him' hr2).const_mul (τ ^ 2)
    have iA := (Sector.plus.trectInt_kerP (p := .A) (by decide) him' hr2).const_mul
      (-(2 * I / π) * τ)
    have iH := (h2StripKer.trectInt him' hr0 hr1 hr2).const_mul (2 * I / π)
    have e := TrectVal_add Sector.plus (iB.add iA) iH
    rw [TrectVal_add Sector.plus iB iA, TrectVal_const_mul, TrectVal_const_mul,
      TrectVal_const_mul] at e
    have hφ : Sector.plus.u2Ker τ' = fun z => τ ^ 2 * Sector.plus.kerP .B τ' z +
        -(2 * I / π) * τ * Sector.plus.kerP .A τ' z + 2 * I / π * h2StripKer.K τ' z := by
      funext z
      change _ = _ + _ + 2 * I / π * H2 τ' z
      simp only [Sector.u2Ker, Sector.kerP, Sector.Aker, Sector.Bker, hc]
      ring
    have hg : (fun z : ℍ => Sector.plus.sign * (z : ℂ) ^ 2 *
          Sector.plus.u2Ker τ' (ModularGroup.S • z)) = fun z => τ ^ 2 * Sector.plus.g3P .B τ' z +
        -(2 * I / π) * τ * Sector.plus.g3P .A τ' z + 2 * I / π * h2StripKer.g3 τ' z := by
      funext z
      rw [hφ, Sector.plus.g3P_def, Sector.plus.g3P_def]
      simp only [StripKer.g3]
      change _ = _ + _ + 2 * I / π * (1 * (z : ℂ) ^ 2 * H2 τ' (ModularGroup.S • z))
      simp only [Sector.sign]
      change _ = _ + _ + 2 * I / π * (1 * (z : ℂ) ^ 2 * h2StripKer.K τ' (ModularGroup.S • z))
      ring
    simp only [Sector.u2T, add_apply, smul_apply, smul_eq_mul,
      Sector.plus.hiP_apply (p := .B) (by decide) h.1 x,
      Sector.plus.hiP_apply (p := .A) (by decide) h.1 x, h2StripKer.hiT_apply .plus h x]
    rw [hg, hφ, e]
  · have hφ : Sector.minus.u2Ker τ' = fun z => 2 * I / π * psStripKer.K τ' z := rfl
    have hg : (fun z : ℍ => Sector.minus.sign * (z : ℂ) ^ 2 *
          Sector.minus.u2Ker τ' (ModularGroup.S • z)) =
        fun z => 2 * I / π * psStripKer.g3 τ' z := by
      funext z
      rw [hφ]
      simp only [StripKer.g3, Sector.sign]
      change _ = 2 * I / π * (-1 * (z : ℂ) ^ 2 * psStripKer.K τ' (ModularGroup.S • z))
      ring
    simp only [Sector.u2T, smul_apply, smul_eq_mul, psStripKer.hiT_apply .minus h x]
    rw [hg, hφ, TrectVal_const_mul]

end StripFamily

/-! ### Section 5D: the `B` residue identity at `w = S • τ` -/

section BResidue

/-- `πi · g_{3,B}(S•τ, z) = g₃(S•τ + 1, z) + sign · τ⁴ · g₃(τ, z)` off the orbit. -/
private lemma Sector.g3B_S_smul_eq (s : Sector) (τ z : ℍ)
    (hdisj : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • (ModularGroup.S • τ)) :
    π * I * s.g3B (ModularGroup.S • τ) z =
      s.g3 ((1 : ℝ) +ᵥ ModularGroup.S • τ) z + s.sign * (τ : ℂ) ^ 4 * s.g3 τ z := by
  have h1 := s.g3_eq ((1 : ℝ) +ᵥ ModularGroup.S • τ) z
  have hA : s.g3A ((1 : ℝ) +ᵥ ModularGroup.S • τ) z = s.g3A (ModularGroup.S • τ) z := by
    simp only [Sector.g3A, s.Aker_tau_vadd_one _ _ hdisj]
  have hB : s.g3B ((1 : ℝ) +ᵥ ModularGroup.S • τ) z = s.g3B (ModularGroup.S • τ) z := by
    rw [s.g3B_def, s.g3B_def, s.Bker_tau_vadd_one]
  have h2 := s.g3_eq (ModularGroup.S • τ) z
  have h3 := s.g3_tau_S_smul τ z
  rw [hA, hB, UpperHalfPlane.coe_vadd] at h1
  push_cast at h1
  linear_combination -h1 + h2 - h3

/-- The orbit of `S • τ` is the orbit of `τ`. -/
private lemma disj_S_of_disj {τ z : ℍ} (h : ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • τ) :
    ∀ γ : SL(2, ℤ), ModularGroup.S • z ≠ γ • (ModularGroup.S • τ) :=
  fun γ heq => h (γ * ModularGroup.S) (by rw [mul_smul]; exact heq)

/-- `g₃(S•τ + 1, ·)` has a removable singularity at `τ - 1`. -/
private lemma Sector.exists_tendsto_g3_TS {τ : ℍ} (s : Sector) (hτ : 1 < τ.im) :
    ∃ L : ℂ, Tendsto (fun u => s.g3 ((1 : ℝ) +ᵥ ModularGroup.S • τ) (ofComplex u))
      (𝓝[≠] ((τ : ℂ) - 1)) (𝓝 L) := by
  set ρ : ℍ := (1 : ℝ) +ᵥ ModularGroup.S • τ with hρ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h4 : E₄ ρ ≠ 0 := by
    rw [hρ, E₄_vadd_one, E₄_S_smul]
    exact mul_ne_zero (pow_ne_zero _ hτ0) (E₄_ne_zero_of_im_gt_one hτ)
  have h6 : E₆ ρ ≠ 0 := by
    rw [hρ, E₆_vadd_one, E₆_S_smul]
    exact mul_ne_zero (pow_ne_zero _ hτ0) (E₆_ne_zero_of_im_gt_one hτ)
  obtain ⟨L, hL⟩ := s.exists_tendsto_phi_at_S h4 h6
  have hρc : (ρ : ℂ) = 1 - (τ : ℂ)⁻¹ := by
    rw [hρ, UpperHalfPlane.coe_vadd, coe_S_smul]; push_cast; ring
  have hτ1 : (τ : ℂ) - 1 ≠ 0 := by
    intro h
    have : ((τ : ℂ) - 1).im = 0 := by rw [h]; simp
    simp at this; linarith [τ.im_pos]
  have hSρ : ((ModularGroup.S • ρ : ℍ) : ℂ) = -(τ : ℂ) * ((τ : ℂ) - 1)⁻¹ := by
    have h1 : 1 - (τ : ℂ)⁻¹ = ((τ : ℂ) - 1) / (τ : ℂ) := by field_simp
    rw [coe_S_smul, hρc, h1]; field_simp
  have hmapc : ContinuousAt (fun u : ℂ => -u⁻¹ - 1) ((τ : ℂ) - 1) :=
    (continuousAt_id.inv₀ hτ1).neg.sub continuousAt_const
  have hval : -((τ : ℂ) - 1)⁻¹ - 1 = ((ModularGroup.S • ρ : ℍ) : ℂ) := by
    rw [hSρ]; field_simp; ring
  have hmap : Tendsto (fun u : ℂ => -u⁻¹ - 1) (𝓝[≠] ((τ : ℂ) - 1))
      (𝓝[≠] ((ModularGroup.S • ρ : ℍ) : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hval ▸ hmapc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu heq
    apply hu
    rw [Set.mem_singleton_iff, ← hval] at heq
    have h' : u⁻¹ = ((τ : ℂ) - 1)⁻¹ := by linear_combination -heq
    simpa using congrArg (fun x : ℂ => x⁻¹) h'
  have hsq : Tendsto (fun u : ℂ => u ^ 2) (𝓝[≠] ((τ : ℂ) - 1)) (𝓝 (((τ : ℂ) - 1) ^ 2)) :=
    (continuousAt_id.pow 2).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, (hsq.mul (hL.comp hmap)).congr' ?_⟩
  have hU : {u : ℂ | 0 < u.im} ∈ 𝓝 ((τ : ℂ) - 1) :=
    isOpen_upperHalfPlaneSet.mem_nhds (by simpa using τ.im_pos)
  filter_upwards [nhdsWithin_le_nhds hU] with u hu
  have hu0 : (0 : ℝ) < u.im := hu
  have hv : 0 < (-u⁻¹ - 1).im := by
    have : (-u⁻¹ - 1).im = u.im / Complex.normSq u := by simp [Complex.inv_im, neg_div]
    rw [this]; exact div_pos hu0 (Complex.normSq_pos.mpr fun h => by simp [h] at hu0)
  have hS : ModularGroup.S • ofComplex u = (1 : ℝ) +ᵥ ofComplex (-u⁻¹ - 1) := by
    apply UpperHalfPlane.ext
    rw [coe_S_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.ofComplex_apply_of_im_pos hu,
      UpperHalfPlane.ofComplex_apply_of_im_pos hv]
    push_cast; ring
  simp only [Function.comp_apply]
  rw [s.g3_def, hS, s.phi_z_vadd_one, UpperHalfPlane.ofComplex_apply_of_im_pos hu]
  linear_combination (-(u ^ 2 * s.phi ρ (ofComplex (-u⁻¹ - 1)))) * s.sign_sq

/-- Near the right junction rectangle, `w - 1` is orbit-disjoint from `τ` unless `w = τ`. -/
private lemma junction_R_disj {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {w : ℂ} (hw1 : -1 / 20 < w.re)
    (hw2 : w.re < 21 / 20) (hw3 : 21 / 22 < w.im) (hwτ : w ≠ (τ : ℂ))
    (hz0 : 0 < (w - 1).im) :
    ∀ γ : SL(2, ℤ), ModularGroup.S • (⟨w - 1, hz0⟩ : ℍ) ≠ γ • τ := fun γ heq => by
  set z : ℍ := ⟨w - 1, hz0⟩
  have heq' : z = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  have h := junction_orbit hτ (z := z) (by simp [z]; linarith) (-1)
    (by simp [z]; linarith) (by simp [z]; linarith) heq'
  have hc := congrArg UpperHalfPlane.coe h
  simp only [UpperHalfPlane.coe_vadd, z] at hc
  exact hwτ (by push_cast at hc; linear_combination hc)

/-- Near the left junction rectangle, `w + 1` is orbit-disjoint from `τ` unless `w = τ - 1`. -/
private lemma junction_L_disj {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) {w : ℂ} (hw1 : -21 / 20 < w.re)
    (hw2 : w.re < 1 / 20) (hw3 : 21 / 22 < w.im) (hwτ : w ≠ (τ : ℂ) - 1)
    (hz0 : 0 < (w + 1).im) :
    ∀ γ : SL(2, ℤ), ModularGroup.S • (⟨w + 1, hz0⟩ : ℍ) ≠ γ • τ := fun γ heq => by
  set z : ℍ := ⟨w + 1, hz0⟩
  have heq' : z = (ModularGroup.S⁻¹ * γ) • τ := by rw [mul_smul, ← heq, inv_smul_smul]
  have h := junction_orbit hτ (z := z) (by simp [z]; linarith) 0
    (by simp [z]; linarith) (by simp [z]; linarith) heq'
  have hc := congrArg UpperHalfPlane.coe h
  simp only [UpperHalfPlane.coe_vadd, z] at hc
  exact hwτ (by push_cast at hc; linear_combination hc)

/-- The right junction rectangle for `g_{3,B}(S•τ, ·)`: a simple pole at `w = τ` with residue
`sign · τ⁴ · e^{πiτr²} / π²`. -/
private lemma Sector.junctionB_rectR (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) (r2 : ℝ) :
    -ThorRVal 1 (s.g3P .B (ModularGroup.S • τ)) r2 +
        ThorRVal (3 / 2) (s.g3P .B (ModularGroup.S • τ)) r2 +
        I * (∫ y in (1 : ℝ)..(3 / 2), s.g3P .B (ModularGroup.S • τ) (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in (1 : ℝ)..(3 / 2),
          s.g3P .B (ModularGroup.S • τ) (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) *
            cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) =
      2 * π * I * ((s.sign * (τ : ℂ) ^ 4 / (π : ℂ) ^ 2) *
        cexp (π * I * (τ : ℂ) * (r2 : ℂ))) := by
  let E : ℂ → ℂ := fun w => cexp (π * I * w * (r2 : ℂ))
  let f : ℂ → ℂ := fun w => s.g3B (ModularGroup.S • τ) (ofComplex (w - 1)) * E w
  let V : Set ℂ := {w : ℂ | -1 / 20 < w.re ∧ w.re < 21 / 20 ∧ 21 / 22 < w.im}
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτim : 1 < τ.im := by have : τ.im = (τ : ℂ).im := rfl; linarith
  have hE4 := E₄_ne_zero_of_im_gt_one hτim
  have hE6 := E₆_ne_zero_of_im_gt_one hτim
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have hsub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (1 : ℝ) (3 / 2) ⊆ V := by
    rintro w ⟨⟨hw1, hw2⟩, ⟨hw3, -⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ f (V \ {(τ : ℂ)}) := by
    rintro w ⟨⟨hw1, hw2, hw3⟩, hwτ⟩
    have hz0 : 0 < (w - 1).im := by simp; linarith
    let z : ℍ := ⟨w - 1, hz0⟩
    have hd := s.differentiableAt_g3P_z .B (τ := ModularGroup.S • τ) (z := z)
      (disj_S_of_disj (junction_R_disj hτ hw1 hw2 hw3 hwτ hz0))
    have hd' : DifferentiableAt ℂ (fun w => s.g3B (ModularGroup.S • τ) (ofComplex (w - 1))) w :=
      DifferentiableAt.comp (g := fun u => s.g3P .B (ModularGroup.S • τ) (ofComplex u)) w hd
        (differentiableAt_id.sub_const 1)
    exact (hd'.mul (by fun_prop : DifferentiableAt ℂ E w)).differentiableWithinAt
  have hres : ∃ L : ℂ, Tendsto
      (fun w => f w - ((s.sign * (τ : ℂ) ^ 4 / (π : ℂ) ^ 2) * E τ) / (w - τ))
      (𝓝[≠] (τ : ℂ)) (𝓝 L) := by
    obtain ⟨L1, hL1⟩ := s.exists_tendsto_g3_sub_pole_pm_one hE4 hE6 (-1) (Or.inr rfl)
    obtain ⟨L2, hL2⟩ := s.exists_tendsto_g3_TS hτim
    have hmap : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (τ : ℂ))
        (𝓝[≠] ((τ : ℂ) + ((-1 : ℤ) : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((continuous_sub_right (1 : ℂ)).tendsto (τ : ℂ)).mono_left
          (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
        convert this using 2
        push_cast; ring
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        simp only [Set.mem_singleton_iff] at h ⊢
        push_cast at h
        linear_combination h
    have hmap' : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] (τ : ℂ)) (𝓝[≠] ((τ : ℂ) - 1)) := by
      have he : (τ : ℂ) + ((-1 : ℤ) : ℂ) = (τ : ℂ) - 1 := by push_cast; ring
      rwa [he] at hmap
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_gaussExp r2 (τ : ℂ))
    have hEc : Tendsto E (𝓝[≠] (τ : ℂ)) (𝓝 (E τ)) :=
      ((by fun_prop : Continuous E).tendsto _).mono_left nhdsWithin_le_nhds
    refine ⟨_, ((((hL2.comp hmap').mul hEc).const_mul (1 / (π * I))).add
      ((((hL1.comp hmap).mul hEc).const_mul (s.sign * (τ : ℂ) ^ 4 / (π * I))).add
        (hslope.const_mul (s.sign * (τ : ℂ) ^ 4 / (π : ℂ) ^ 2)))).congr' ?_⟩
    have hV : V ∈ 𝓝 (τ : ℂ) := (isOpen_junctionStrip _ _).mem_nhds
      ⟨by linarith, by linarith, by linarith⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hV] with w hw hwV
    obtain ⟨hw1, hw2, hw3⟩ := hwV
    have hz0 : 0 < (w - 1).im := by simp; linarith
    have hid := s.g3B_S_smul_eq τ ⟨w - 1, hz0⟩
      (disj_S_of_disj (junction_R_disj hτ hw1 hw2 hw3 hw hz0))
    have hof : ofComplex (w - 1) = (⟨w - 1, hz0⟩ : ℍ) :=
      UpperHalfPlane.ofComplex_apply_of_im_pos hz0
    have hw' : w - τ ≠ 0 := sub_ne_zero.mpr hw
    simp only [Function.comp, slope_def_field, f, E, hof]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hgB : s.g3B (ModularGroup.S • τ) ⟨w - 1, hz0⟩ =
        (s.g3 ((1 : ℝ) +ᵥ ModularGroup.S • τ) ⟨w - 1, hz0⟩ +
          s.sign * (τ : ℂ) ^ 4 * s.g3 τ ⟨w - 1, hz0⟩) / (π * I) := by
      rw [← hid]; field_simp
    rw [hgB]
    push_cast
    rw [show w - 1 - ((τ : ℂ) + -1) = w - τ by ring]
    field_simp
    have hI : I ^ 2 = -1 := I_sq
    linear_combination (s.sign * (τ : ℂ) ^ 4 * cexp (↑π * I * w * ↑r2)) * hI
  have hrect := integral_boundary_rect_eq_residue_of_simple_pole (a := 0) (b := 1) (y₁ := 1)
    (y₂ := 3 / 2) (V := V) (f := f) (by linarith) (by linarith) (by linarith) (by linarith)
    (isOpen_junctionStrip _ _) hsub hdiff hres
  have hhor : ∀ Y : ℝ, ThorRVal Y (s.g3P .B (ModularGroup.S • τ)) r2 =
      -∫ x in (0 : ℝ)..1, f ((x : ℂ) + (Y : ℂ) * I) := by
    intro Y
    unfold ThorRVal
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, E]
    rw [show ((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I = (x : ℂ) + (Y : ℂ) * I - 1 by push_cast; ring]
    rfl
  have hv1 : ∫ y in (1 : ℝ)..(3 / 2), f (((1 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .B (ModularGroup.S • τ) (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_one, add_sub_cancel_left]
    rfl
  have hv0 : ∫ y in (1 : ℝ)..(3 / 2), f (((0 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .B (ModularGroup.S • τ)
        (ofComplex ((-1 : ℂ) + (y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_zero, zero_add]
    rw [sub_eq_neg_add]
    rfl
  rw [hhor, hhor, ← hv1, ← hv0]
  linear_combination hrect

/-- `g_{3,B}(τ, ·)` has a removable singularity at `S • τ`. -/
private lemma Sector.exists_tendsto_g3B_at_S (s : Sector) {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    ∃ L : ℂ, Tendsto (fun w => s.g3B τ (ofComplex w))
      (𝓝[≠] ((ModularGroup.S • τ : ℍ) : ℂ)) (𝓝 L) := by
  cases s
  · exact exists_tendsto_g3BPlus_at_S h4 h6
  · exact exists_tendsto_g3BMinus_at_S h4 h6

/-- The left junction rectangle for `g_{3,B}(S•τ, ·)`: only the removable point `w = τ - 1`. -/
private lemma Sector.junctionB_rectL (s : Sector) {τ : ℍ} (hτ : (τ : ℂ) ∈ junctionBox) (r2 : ℝ) :
    ThorLVal 1 (s.g3P .B (ModularGroup.S • τ)) r2 -
        ThorLVal (3 / 2) (s.g3P .B (ModularGroup.S • τ)) r2 +
        I * (∫ y in (1 : ℝ)..(3 / 2),
          s.g3P .B (ModularGroup.S • τ) (ofComplex ((1 : ℂ) + (y : ℂ) * I)) *
            cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ))) -
        I * (∫ y in (1 : ℝ)..(3 / 2), s.g3P .B (ModularGroup.S • τ) (ofComplex ((y : ℂ) * I)) *
          cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ))) = 0 := by
  let E : ℂ → ℂ := fun w => cexp (π * I * w * (r2 : ℂ))
  let f : ℂ → ℂ := fun w => s.g3B (ModularGroup.S • τ) (ofComplex (w + 1)) * E w
  let V : Set ℂ := {w : ℂ | -21 / 20 < w.re ∧ w.re < 1 / 20 ∧ 21 / 22 < w.im}
  have hτ' := hτ
  obtain ⟨h1, h2, h3, h4⟩ := hτ'
  have hτim : 1 < τ.im := by have : τ.im = (τ : ℂ).im := rfl; linarith
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hE4 : E₄ (ModularGroup.S • τ) ≠ 0 := by
    rw [E₄_S_smul]; exact mul_ne_zero (pow_ne_zero _ hτ0) (E₄_ne_zero_of_im_gt_one hτim)
  have hE6 : E₆ (ModularGroup.S • τ) ≠ 0 := by
    rw [E₆_S_smul]; exact mul_ne_zero (pow_ne_zero _ hτ0) (E₆_ne_zero_of_im_gt_one hτim)
  have hSS : ((ModularGroup.S • (ModularGroup.S • τ) : ℍ) : ℂ) = (τ : ℂ) := by
    rw [coe_S_smul, coe_S_smul]; simp
  have hsub : Set.Icc (-1 : ℝ) 0 ×ℂ Set.Icc (1 : ℝ) (3 / 2) ⊆ V := by
    rintro w ⟨⟨hw1, hw2⟩, ⟨hw3, -⟩⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdiff : DifferentiableOn ℂ f (V \ {(τ : ℂ) - 1}) := by
    rintro w ⟨⟨hw1, hw2, hw3⟩, hwτ⟩
    have hz0 : 0 < (w + 1).im := by simp; linarith
    let z : ℍ := ⟨w + 1, hz0⟩
    have hd := s.differentiableAt_g3P_z .B (τ := ModularGroup.S • τ) (z := z)
      (disj_S_of_disj (junction_L_disj hτ hw1 hw2 hw3 hwτ hz0))
    have hd' : DifferentiableAt ℂ (fun w => s.g3B (ModularGroup.S • τ) (ofComplex (w + 1))) w :=
      DifferentiableAt.comp (g := fun u => s.g3P .B (ModularGroup.S • τ) (ofComplex u)) w hd
        (differentiableAt_id.add_const 1)
    exact (hd'.mul (by fun_prop : DifferentiableAt ℂ E w)).differentiableWithinAt
  have hres : ∃ L : ℂ, Tendsto (fun w => f w - 0 / (w - ((τ : ℂ) - 1)))
      (𝓝[≠] ((τ : ℂ) - 1)) (𝓝 L) := by
    obtain ⟨L, hL⟩ := s.exists_tendsto_g3B_at_S hE4 hE6
    rw [hSS] at hL
    have hmap : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] ((τ : ℂ) - 1)) (𝓝[≠] (τ : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (((continuous_id.add continuous_const : Continuous fun w : ℂ => w + 1)).tendsto
          ((τ : ℂ) - 1)).mono_left
          (nhdsWithin_le_nhds (s := {(τ : ℂ) - 1}ᶜ))
        convert this using 2 <;> simp
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        simp only [Set.mem_singleton_iff] at h ⊢
        linear_combination h
    have hEc : Tendsto E (𝓝[≠] ((τ : ℂ) - 1)) (𝓝 (E ((τ : ℂ) - 1))) :=
      ((by fun_prop : Continuous E).tendsto _).mono_left nhdsWithin_le_nhds
    refine ⟨_, ((hL.comp hmap).mul hEc).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [f]
  have hrect := integral_boundary_rect_eq_residue_of_simple_pole (a := -1) (b := 0) (y₁ := 1)
    (y₂ := 3 / 2) (V := V) (f := f) (by rw [Complex.sub_re, Complex.one_re]; linarith)
    (by rw [Complex.sub_re, Complex.one_re]; linarith)
    (by rw [Complex.sub_im, Complex.one_im]; linarith)
    (by rw [Complex.sub_im, Complex.one_im]; linarith) (isOpen_junctionStrip _ _) hsub hdiff hres
  rw [mul_zero] at hrect
  have hhor : ∀ Y : ℝ, ThorLVal Y (s.g3P .B (ModularGroup.S • τ)) r2 =
      ∫ x in (-1 : ℝ)..0, f ((x : ℂ) + (Y : ℂ) * I) := by
    intro Y
    unfold ThorLVal
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f, E]
    rw [show ((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I = (x : ℂ) + (Y : ℂ) * I + 1 by push_cast; ring]
    rfl
  have hv0 : ∫ y in (1 : ℝ)..(3 / 2), f (((0 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .B (ModularGroup.S • τ)
        (ofComplex ((1 : ℂ) + (y : ℂ) * I)) * cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_zero, zero_add]
    rw [add_comm]
    rfl
  have hv1 : ∫ y in (1 : ℝ)..(3 / 2), f (((-1 : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (1 : ℝ)..(3 / 2), s.g3P .B (ModularGroup.S • τ) (ofComplex ((y : ℂ) * I)) *
        cexp (π * I * ((-1 : ℂ) + (y : ℂ) * I) * (r2 : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, E, Complex.ofReal_neg, Complex.ofReal_one, neg_add_cancel_comm]
    rfl
  rw [hhor, hhor, ← hv0, ← hv1]
  linear_combination hrect

private lemma Sector.continuousOn_g3B_junction_line (s : Sector) {τ : ℍ}
    (hτ : (τ : ℂ) ∈ junctionBox) (m : ℤ) :
    ContinuousOn (fun y : ℝ => s.g3P .B (ModularGroup.S • τ) (ofComplex ((m : ℂ) + (y : ℂ) * I)))
      (Set.Icc 1 (3 / 2)) := by
  intro y hy
  have hy0 : 0 < ((m : ℂ) + (y : ℂ) * I).im := by simp; linarith [hy.1]
  let z : ℍ := ⟨(m : ℂ) + (y : ℂ) * I, hy0⟩
  have hd := s.differentiableAt_g3P_z .B (τ := ModularGroup.S • τ) (z := z)
    (disj_S_of_disj (junction_int_line_disjoint hτ (by simp [z]; linarith [hy.1]) m
      (by simp [z])))
  exact (hd.continuousAt.comp_of_eq
    (by fun_prop : Continuous fun y : ℝ => (m : ℂ) + (y : ℂ) * I).continuousAt
      rfl).continuousWithinAt

/-- **`B` residue identity.** For `τ` in the junction box with `S • τ` in the off-axis `lo` box,
`T_1(B_s(S•τ)) - T_{3/2}(B_s(S•τ)) = -πi · sign · τ⁴ · e^{πiτr²} / π²`. -/
private lemma Sector.trectB_S_one_sub_three_halves (s : Sector) {τ : ℍ}
    (hτ : (τ : ℂ) ∈ junctionBox) (hw : InLoOff ((ModularGroup.S • τ : ℍ) : ℂ)) {r2 : ℝ}
    (hr2 : 0 ≤ r2) :
    TrectVal s 1 (s.kerP .B (ModularGroup.S • τ)) (s.g3P .B (ModularGroup.S • τ)) r2 -
        TrectVal s (3 / 2) (s.kerP .B (ModularGroup.S • τ)) (s.g3P .B (ModularGroup.S • τ)) r2 =
      -(π * I) * ((s.sign * (τ : ℂ) ^ 4 / (π : ℂ) ^ 2) * cexp (π * I * (τ : ℂ) * (r2 : ℂ))) := by
  obtain ⟨hr1, hr2', hi1, hi2⟩ := hw
  obtain ⟨C, hC, hbd⟩ := s.exists_bound_lo_kerP_on_ray .B
  have hbd' : ∀ a : ℝ, 2 / 3 ≤ a → ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi a)),
      ‖s.kerP .B (ModularGroup.S • τ) (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u) := by
    intro a ha
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : a < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    exact hbd _ hr1 hr2' hi1 hi2 u hu0 (by linarith)
  have hint_v : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * s.kerP .B (ModularGroup.S • τ) (ofComplex (I * (u : ℂ))) *
        cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi (3 / 2 : ℝ)⁻¹) volume :=
    integrableOn_vert_integrand (C := C) (by norm_num) hr2
      (s.aestronglyMeasurable_kerP_ray_off .B hr1 hr2' hi1 (by norm_num)) (hbd' _ (by norm_num))
  have hint_u := (integrableOn_ray_integrands (C := C) hr2
    (s.aestronglyMeasurable_kerP_ray_off .B hr1 hr2' hi1 one_pos) (hbd' 1 (by norm_num))).2
  have hEc : Continuous fun y : ℝ => cexp (π * I * ((y : ℂ) * I) * (r2 : ℂ)) := by fun_prop
  have hL := ((s.continuousOn_g3B_junction_line hτ 1).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hR := ((s.continuousOn_g3B_junction_line hτ (-1)).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have h0 := ((s.continuousOn_g3B_junction_line hτ 0).mul
    hEc.continuousOn).intervalIntegrable_of_Icc (μ := volume)
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, zero_add] at hL hR h0
  have key := TrectVal_sub_eq_of_rect_integrals s (Y₁ := 1) (Y₂ := 3 / 2) one_pos (by norm_num)
    (φ := s.kerP .B (ModularGroup.S • τ)) (g3 := s.g3P .B (ModularGroup.S • τ)) (r2 := r2)
    (resL := 0) (resR := 2 * π * I * ((s.sign * (τ : ℂ) ^ 4 / (π : ℂ) ^ 2) *
      cexp (π * I * (τ : ℂ) * (r2 : ℂ))))
    (s.g3P_def .B _) (s.g3P_second_diff .B _)
    hint_v hint_u hL hR h0 (s.junctionB_rectL hτ r2) (s.junctionB_rectR hτ r2)
  rw [key]
  ring

end BResidue

/-! ### Section 5E: the `U₂` formula on `hiStrip ∩ Ω_S`

For `τ` in the strip `0 < Re τ < 1, Im τ > 11/10` with `Im (S • τ) > 7/10`,
`τ⁻⁴ F_s(S • τ + 1) = -s F_s(τ) + πi U₂T_s(τ) + τ⁻⁴ e(S • τ + 1)`. On a small box it is the
shift law of `F_s` at `S • τ`, the `S`-law of `F_s`, the `τ`-`S`-law of the `B` kernel
(Section 5B) and the `B` residue identity (Section 5D); the identity theorem carries it to all
of `hiStrip ∩ Ω_S`. -/

section U2Formula

private lemma u2_box_bounds {w : ℂ}
    (hw : w ∈ Set.Ioo (1 / 8 : ℝ) (1 / 5) ×ℂ Set.Ioo (9 / 8 : ℝ) (6 / 5)) :
    -3 / 4 < (-w⁻¹).re ∧ (-w⁻¹).re < -1 / 25 ∧ 7 / 10 < (-w⁻¹).im ∧ (-w⁻¹).im < 7 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
  obtain ⟨hr, hi⟩ := neg_inv_re_im w
  have hx2 : w.re ^ 2 < 1 / 25 := by nlinarith
  have hx2' : 1 / 64 < w.re ^ 2 := by nlinarith
  have hy2 : w.im ^ 2 < 36 / 25 := by nlinarith
  have hy2' : 81 / 64 < w.im ^ 2 := by nlinarith
  have hden : 0 < w.re ^ 2 + w.im ^ 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr, lt_div_iff₀ hden]; nlinarith
  · rw [hr, div_lt_iff₀ hden]; nlinarith
  · rw [hi, lt_div_iff₀ hden]; nlinarith
  · rw [hi, div_lt_iff₀ hden]; nlinarith

/-- The scalar bookkeeping behind `Sector.u2_box`. -/
private lemma u2_alg {w A F Bt T1 e1 e0 ew σ : ℂ} (hw : w ≠ 0)
    (hSlaw : (w ^ 4)⁻¹ * A = -σ * F + (σ * ew + (w ^ 4)⁻¹ * e0))
    (hres : T1 - Bt = -(π * I) * ((σ * w ^ 4 / (π : ℂ) ^ 2) * ew)) :
    (w ^ 4)⁻¹ * (A + π * I * (Bt + (π * I)⁻¹ * (e1 - e0))) =
      -σ * F + π * I * ((w ^ 4)⁻¹ * T1) + (w ^ 4)⁻¹ * e1 := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hT1 : T1 = Bt - π * I * ((σ * w ^ 4 / (π : ℂ) ^ 2) * ew) := by linear_combination hres
  have hA : A = w ^ 4 * (-σ * F + (σ * ew + (w ^ 4)⁻¹ * e0)) := by
    rw [← hSlaw]; field_simp
  rw [hT1, hA]
  field_simp
  linear_combination (σ * ew * w ^ 4) * I_sq

/-- The pointwise `U₂` formula on the box `1/8 < Re w < 1/5, 9/8 < Im w < 6/5`. -/
private lemma Sector.u2_box (s : Sector) {w : ℂ}
    (hw : w ∈ Set.Ioo (1 / 8 : ℝ) (1 / 5) ×ℂ Set.Ioo (9 / 8 : ℝ) (6 / 5)) (x : E8) :
    (w ^ 4)⁻¹ * s.globF (-w⁻¹ + 1) x = -s.sign * s.globF w x + π * I * s.u2T w x +
      (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹ + 1) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_box.mp hw
  obtain ⟨g1, g2, g3, g4⟩ := u2_box_bounds hw
  have hw0 : 0 < w.im := by linarith
  have hw' : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw0; exact lt_irrefl 0 hw0
  have hS0 : 0 < (-w⁻¹).im := by linarith
  have hτ : ((ofComplex w : ℍ) : ℂ) = w := coe_ofComplex hw0
  have hSτ : ((ModularGroup.S • ofComplex w : ℍ) : ℂ) = -w⁻¹ := by rw [coe_S_smul, hτ]
  have hτJ : ((ofComplex w : ℍ) : ℂ) ∈ junctionBox := by
    rw [hτ]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have habs : |(-w⁻¹).re| = -(-w⁻¹).re := abs_of_neg (by linarith)
  have hSoff : InLoOff ((ModularGroup.S • ofComplex w : ℍ) : ℂ) := by
    rw [hSτ]; exact ⟨by rw [habs]; linarith, by rw [habs]; linarith, g3.le, g4.le⟩
  have hr2 : (0 : ℝ) ≤ ‖x‖ ^ 2 := by positivity
  have hSlaw := congrArg (fun f : 𝓢(E8, ℂ) => f x) (s.globF_S (τ := ofComplex w)
    (by rw [← UpperHalfPlane.coe_im, hτ]; linarith)
    (by rw [← UpperHalfPlane.coe_im, hSτ]; exact g3))
  simp only [Sector.sErr, smul_apply, add_apply, smul_eq_mul, gaussianComplexSchwartz_apply,
    hτ, hSτ] at hSlaw
  have hB : s.globB (-w⁻¹) = s.bandB1 (-w⁻¹) := by
    rw [s.globB_eq_bandB_sub g3 g4 0 (by simp only [Int.cast_zero, sub_zero]; rw [habs]; linarith),
      Int.cast_zero, sub_zero]
    exact s.bandB_eq_bandB1 (mem_box.mpr ⟨by linarith, g2, g3, g4⟩)
  have hlo := s.loOffP_apply .B (τ := -w⁻¹) (by rw [habs]; linarith) (by rw [habs]; linarith)
    g3.le g4.le x
  rw [ofComplex_neg_inv hw0] at hlo
  have hu2 := s.u2T_apply (τ := w) ⟨by linarith, by linarith, by linarith⟩ x
  have hφ : s.u2Ker (ofComplex w) = fun z =>
      (((ofComplex w : ℍ) : ℂ) ^ 4)⁻¹ * s.kerP .B (ModularGroup.S • ofComplex w) z := by
    funext z; exact (s.Bker_tau_S_smul _ z).symm
  have hg : (fun z : ℍ => s.sign * (z : ℂ) ^ 2 * s.u2Ker (ofComplex w) (ModularGroup.S • z)) =
      fun z => (((ofComplex w : ℍ) : ℂ) ^ 4)⁻¹ * s.g3P .B (ModularGroup.S • ofComplex w) z := by
    funext z; exact (s.g3B_tau_S_smul _ z).symm
  rw [hg, hφ, TrectVal_const_mul] at hu2
  have hres := s.trectB_S_one_sub_three_halves hτJ hSoff hr2
  rw [hτ] at hres hu2
  have hc1 : ((ofComplex (-w⁻¹ + 1) : ℍ) : ℂ) = -w⁻¹ + 1 := coe_ofComplex (by simpa using hS0)
  have hc0 : ((ofComplex (-w⁻¹) : ℍ) : ℂ) = -w⁻¹ := coe_ofComplex hS0
  rw [s.globF_add_one, add_apply, smul_apply, hB]
  simp only [Sector.bandB1, corrB, add_apply, smul_apply, sub_apply, smul_eq_mul,
    gaussianComplexSchwartz_apply, hc1, hc0]
  rw [hlo, hu2]
  exact u2_alg hw' hSlaw hres

private lemma isOpen_hiStrip : IsOpen hiStrip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

private lemma convex_hiStrip : Convex ℝ hiStrip := by
  have e : hiStrip = {w : ℂ | 11 / 10 < w.im} ∩ ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < 1}) := rfl
  rw [e]
  exact (convex_halfSpace_im_gt _).inter
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))

/-- **The pointwise `U₂` formula on `hiStrip ∩ Ω_S`** (identity theorem from `Sector.u2_box`). -/
private lemma Sector.u2_pt (s : Sector) {w : ℂ} (hw : w ∈ hiStrip ∩ omegaS) (x : E8) :
    (w ^ 4)⁻¹ * s.globF (-w⁻¹ + 1) x = -s.sign * s.globF w x + π * I * s.u2T w x +
      (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹ + 1) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  have hopen : IsOpen (hiStrip ∩ omegaS) := isOpen_hiStrip.inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball)
  have hconn : IsPreconnected (hiStrip ∩ omegaS) :=
    (convex_hiStrip.inter ((convex_halfSpace_im_gt _).inter (convex_ball _ _))).isPreconnected
  have hne : ∀ w ∈ hiStrip ∩ omegaS, w ≠ 0 := fun w hw h => by
    have := hw.1.1; rw [h, Complex.zero_im] at this; linarith
  have hev0 : ∀ {G : ℂ → 𝓢(E8, ℂ)} {w : ℂ}, SchwartzHoloAt G w →
      DifferentiableAt ℂ (fun w => G w x) w := fun h => by
    simpa only [iteratedFDeriv_zero_apply] using h 0 x (fun _ => 0)
  have hf : DifferentiableOn ℂ (fun w => (w ^ 4)⁻¹ * s.globF (-w⁻¹ + 1) x)
      (hiStrip ∩ omegaS) := by
    intro w hw
    have hw0 := hne w hw
    have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have hS : 7 / 10 < (-w⁻¹ + 1).im := by simpa using (mem_omegaS.mp hw.2).2
    have hinv : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹ + 1) w := by
      fun_prop (disch := assumption)
    have h1 : DifferentiableAt ℂ (fun w => s.globF (-w⁻¹ + 1) x) w :=
      DifferentiableAt.comp (g := fun z => s.globF z x) w (hev0 (s.schwartzHoloAt_globF hS)) hinv
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 4)⁻¹) w := by fun_prop (disch := assumption)
    exact (h2.mul h1).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w => -s.sign * s.globF w x + π * I * s.u2T w x +
      (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹ + 1) * ((‖x‖ ^ 2 : ℝ) : ℂ))) (hiStrip ∩ omegaS) := by
    intro w hw
    have hw0 := hne w hw
    have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have h1 : DifferentiableAt ℂ (fun w => s.globF w x) w :=
      hev0 (s.schwartzHoloAt_globF (by linarith [hw.1.1]))
    have h2 : DifferentiableAt ℂ (fun w => s.u2T w x) w := hev0 (s.schwartzHoloAt_u2T hw.1)
    have h3 : DifferentiableAt ℂ (fun w : ℂ =>
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹ + 1) * ((‖x‖ ^ 2 : ℝ) : ℂ))) w := by
      fun_prop (disch := assumption)
    exact ((((differentiableAt_const _).mul h1).add
      ((differentiableAt_const _).mul h2)).add h3).differentiableWithinAt
  have hbox : Set.Ioo (1 / 8 : ℝ) (1 / 5) ×ℂ Set.Ioo (9 / 8 : ℝ) (6 / 5) ∈
      𝓝 ((3 / 20 : ℂ) + (23 / 20 : ℂ) * I) :=
    (isOpen_box _ _ _ _).mem_nhds (mem_box.mpr ⟨by simp; norm_num, by simp; norm_num,
      by simp; norm_num, by simp; norm_num⟩)
  have h0 : (3 / 20 : ℂ) + (23 / 20 : ℂ) * I ∈ hiStrip ∩ omegaS := by
    have hb := mem_box.mp (mem_of_mem_nhds hbox)
    obtain ⟨-, -, g3, -⟩ := u2_box_bounds (mem_of_mem_nhds hbox)
    exact ⟨⟨by linarith [hb.2.2.1], by linarith [hb.1], by linarith [hb.2.1]⟩,
      mem_omegaS.mpr ⟨by linarith [hb.2.2.1], g3⟩⟩
  have hev : (fun w => (w ^ 4)⁻¹ * s.globF (-w⁻¹ + 1) x) =ᶠ[𝓝 ((3 / 20 : ℂ) + (23 / 20 : ℂ) * I)]
      (fun w => -s.sign * s.globF w x + π * I * s.u2T w x +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹ + 1) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
    filter_upwards [hbox] with w hw using s.u2_box hw x
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hopen)
    hconn h0 hev hw

/-- **The `U₂` formula** on `hiStrip ∩ Ω_S`:
`τ⁻⁴ F_s(S • τ + 1) = -s F_s(τ) + πi U₂T_s(τ) + τ⁻⁴ e(S • τ + 1)`. -/
private lemma Sector.u2_formula (s : Sector) {w : ℂ} (hw : w ∈ hiStrip ∩ omegaS) :
    (w ^ 4)⁻¹ • s.globF (-w⁻¹ + 1) = (-s.sign) • s.globF w + (π * I) • s.u2T w +
      (w ^ 4)⁻¹ • gaussianComplexSchwartz (ofComplex (-w⁻¹ + 1)) := by
  have hS : 0 < (-w⁻¹ + 1).im := by
    have := (mem_omegaS.mp hw.2).2; simp only [Complex.add_im, Complex.one_im]; linarith
  ext x
  simp only [smul_apply, add_apply, smul_eq_mul, gaussianComplexSchwartz_apply, coe_ofComplex hS]
  exact s.u2_pt hw x

end U2Formula

/-! ### Section 5F: row 3 of the `T`-law for `U₂` and the strip/`Ω_S` gluing

On `Ω_S`, `U₂ = V(w) = w⁻⁴ F(S•w + 1)` satisfies the row-3 shift law
`V(w + 1) = s V(w) + R(w)`, `R(w) = 2F(w) - 2s E(w) + w⁻⁴ E(S•w - 1)` (`Sector.u2V_add_one`,
from the `S`-law at `w` and at `S•w - 1` and `F(z) = 2F(z + 1) - F(z + 2)`). On the strip, `U₂` is
`G(w) = -s F(w) + πi U₂T(w) + w⁻⁴ e(S•w + 1)`; `G = V` on `hiStrip ∩ Ω_S` and
`G(w) = s V(w - 1) + R(w - 1)` on `hiStrip ∩ (Ω_S + 1)`. -/

section U2Shift

/-- The complex Gaussian `e(w)` as a function of `w : ℂ`. -/
private def eC (w : ℂ) : 𝓢(E8, ℂ) := gaussianComplexSchwartz (ofComplex w)

/-- The `S`-inhomogeneity `E_s(w) = s e(w) + w⁻⁴ e(-w⁻¹)` as a function of `w : ℂ`. -/
private def Sector.errC (s : Sector) (w : ℂ) : 𝓢(E8, ℂ) :=
  s.sign • eC w + (w ^ 4)⁻¹ • eC (-w⁻¹)

private lemma eC_apply {w : ℂ} (hw : 0 < w.im) (x : E8) :
    eC w x = cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
  simp only [eC, gaussianComplexSchwartz_apply, coe_ofComplex hw]

/-- `U₂` on `Ω_S`: `V(w) = w⁻⁴ F(S•w + 1)`. -/
private def Sector.u2V (s : Sector) (w : ℂ) : 𝓢(E8, ℂ) := (w ^ 4)⁻¹ • s.globF (-w⁻¹ + 1)

/-- The row-3 inhomogeneity `2F(w) - 2s E(w) + w⁻⁴ E(S•w - 1)`. -/
private def Sector.u2R (s : Sector) (w : ℂ) : 𝓢(E8, ℂ) :=
  (2 : ℂ) • s.globF w + (-2 * s.sign) • s.errC w + (w ^ 4)⁻¹ • s.errC (-w⁻¹ - 1)

private lemma Sector.globF_eq_two_sub (s : Sector) (z : ℂ) :
    s.globF z = (2 : ℂ) • s.globF (z + 1) - s.globF (z + 2) := by
  have h1 := s.globF_add_one z
  have h2 := s.globF_add_one (z + 1)
  rw [s.globB_add_one, show z + 1 + 1 = z + 2 by ring] at h2
  rw [h2, h1]; ext x; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma u2_T_alg {w u a b c f eu ew eiu eiw σ : ℂ} (hw : w ≠ 0) (hw1 : w + 1 ≠ 0)
    (hu : u = -w⁻¹ - 1) (hσ : σ ^ 2 = 1)
    (Hu : (u ^ 4)⁻¹ * a = -σ * (2 * c - b) + (σ * eu + (u ^ 4)⁻¹ * eiu))
    (Hw : (w ^ 4)⁻¹ * c = -σ * f + (σ * ew + (w ^ 4)⁻¹ * eiw)) :
    ((w + 1) ^ 4)⁻¹ * a = σ * ((w ^ 4)⁻¹ * b) +
      (2 * f + -2 * σ * (σ * ew + (w ^ 4)⁻¹ * eiw) + (w ^ 4)⁻¹ * (σ * eu + (u ^ 4)⁻¹ * eiu)) := by
  have hp : (u ^ 4)⁻¹ = w ^ 4 / (w + 1) ^ 4 := by
    rw [hu, show -w⁻¹ - 1 = -((w + 1) / w) by field_simp; ring, neg_pow, div_pow]
    norm_num
  rw [hp] at Hu ⊢
  have hW : w ^ 4 ≠ 0 := pow_ne_zero 4 hw
  linear_combination (norm := skip) (w ^ 4)⁻¹ * Hu + (-2 * σ) * Hw + 2 * f * hσ
  field_simp
  ring

/-- **Row 3 of the `T`-law for `V` on `Ω_S`:** `V(w + 1) = s V(w) + R(w)`. -/
private lemma Sector.u2V_add_one (s : Sector) {w : ℂ} (hw : w ∈ omegaS) (hw1 : w + 1 ∈ omegaS) :
    s.u2V (w + 1) = s.sign • s.u2V w + s.u2R w := by
  obtain ⟨hwi, hwS⟩ := mem_omegaS.mp hw
  obtain ⟨-, hw1S⟩ := mem_omegaS.mp hw1
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hwi; linarith
  have hw10 : w + 1 ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  set u : ℂ := -w⁻¹ - 1 with hu_def
  have hu0 : u ≠ 0 := by
    rw [hu_def]; intro h; apply hw10; field_simp at h; linear_combination -h
  have hui : (-u⁻¹) = -(w + 1)⁻¹ + 1 := by
    rw [hu_def, show -w⁻¹ - 1 = -((w + 1) / w) by field_simp; ring, inv_neg, neg_neg, inv_div]
    field_simp; ring
  have hu : u ∈ omegaS := mem_omegaS.mpr ⟨by simpa [hu_def] using hwS, by
    rw [hui]; simpa using hw1S⟩
  have hσ : s.sign ^ 2 = 1 := by cases s <;> simp [Sector.sign]
  ext x
  have Hu := s.sLaw_pt hu x
  have Hw := s.sLaw_pt hw x
  have h2 := s.globF_eq_two_sub u
  rw [show u + 1 = -w⁻¹ by rw [hu_def]; ring, show u + 2 = -w⁻¹ + 1 by rw [hu_def]; ring] at h2
  rw [h2] at Hu
  have hpos : ∀ z : ℂ, z ∈ omegaS → 0 < z.im ∧ 0 < (-z⁻¹).im := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_omegaS.mp hz; constructor <;> linarith
  simp only [Sector.u2V, Sector.u2R, Sector.errC, smul_apply, add_apply, sub_apply,
    smul_eq_mul] at Hu ⊢
  rw [← hu_def, ← hui]
  simp only [eC_apply (hpos w hw).1, eC_apply (hpos w hw).2, eC_apply (hpos u hu).1,
    eC_apply (hpos u hu).2] at Hu Hw ⊢
  exact u2_T_alg hw0 hw10 hu_def hσ Hu Hw

/-! #### Holomorphy helpers and the strip formula `G` -/

private lemma SchwartzHoloAt.smul_fun {c : ℂ → ℂ} {F : ℂ → 𝓢(E8, ℂ)} {w₀ : ℂ}
    (hc : DifferentiableAt ℂ c w₀) (hF : SchwartzHoloAt F w₀) :
    SchwartzHoloAt (fun w => c w • F w) w₀ := fun q x v => by
  simp only [iteratedFDeriv_schwartz_smul]
  exact hc.mul (hF q x v)

private lemma SchwartzHoloAt.comp {F : ℂ → 𝓢(E8, ℂ)} {g : ℂ → ℂ} {w₀ : ℂ}
    (hF : SchwartzHoloAt F (g w₀)) (hg : DifferentiableAt ℂ g w₀) :
    SchwartzHoloAt (fun w => F (g w)) w₀ := fun q x v =>
  DifferentiableAt.comp (g := fun z => iteratedFDeriv ℝ q (F z) x v) w₀ (hF q x v) hg

private lemma schwartzHoloAt_eC {w₀ : ℂ} (h : 0 < w₀.im) : SchwartzHoloAt eC w₀ := by
  intro q x v
  have hd := differentiableAt_iteratedFDeriv_gaussianComplex q x v (ofComplex w₀)
  rw [coe_ofComplex h] at hd
  exact hd

private lemma Sector.schwartzHoloAt_errC (s : Sector) {w₀ : ℂ} (h : 0 < w₀.im) :
    SchwartzHoloAt s.errC w₀ := by
  have hw0 : w₀ ≠ 0 := fun e => by rw [e, Complex.zero_im] at h; exact lt_irrefl _ h
  have hw4 : w₀ ^ 4 ≠ 0 := pow_ne_zero 4 hw0
  have hS : 0 < (-w₀⁻¹).im := by
    have := (neg_inv_re_im w₀).2
    rw [this]; exact div_pos h (by nlinarith [sq_nonneg w₀.re])
  refine SchwartzHoloAt.add (SchwartzHoloAt.smul_fun (differentiableAt_const _)
    (schwartzHoloAt_eC h)) (SchwartzHoloAt.smul_fun (by fun_prop (disch := assumption)) ?_)
  exact SchwartzHoloAt.comp (g := fun w : ℂ => -w⁻¹) (schwartzHoloAt_eC hS)
    (by fun_prop (disch := assumption))

private lemma Sector.schwartzHoloAt_u2V (s : Sector) {w₀ : ℂ} (hw : w₀ ∈ omegaS) :
    SchwartzHoloAt s.u2V w₀ := by
  obtain ⟨h1, h2⟩ := mem_omegaS.mp hw
  have hw0 : w₀ ≠ 0 := fun e => by rw [e, Complex.zero_im] at h1; linarith
  have hw4 : w₀ ^ 4 ≠ 0 := pow_ne_zero 4 hw0
  refine SchwartzHoloAt.smul_fun (by fun_prop (disch := assumption)) ?_
  exact SchwartzHoloAt.comp (g := fun w : ℂ => -w⁻¹ + 1)
    (s.schwartzHoloAt_globF (by simpa using h2)) (by fun_prop (disch := assumption))

private lemma Sector.schwartzHoloAt_u2R (s : Sector) {w₀ : ℂ} (h : 7 / 10 < w₀.im) :
    SchwartzHoloAt s.u2R w₀ := by
  have h0 : 0 < w₀.im := by linarith
  have hw0 : w₀ ≠ 0 := fun e => by rw [e, Complex.zero_im] at h0; exact lt_irrefl _ h0
  have hw4 : w₀ ^ 4 ≠ 0 := pow_ne_zero 4 hw0
  have hS : 0 < (-w₀⁻¹ - 1).im := by
    have := (neg_inv_re_im w₀).2
    rw [Complex.sub_im, Complex.one_im, sub_zero, this]
    exact div_pos h0 (by nlinarith [sq_nonneg w₀.re])
  refine SchwartzHoloAt.add (SchwartzHoloAt.add (SchwartzHoloAt.smul_fun
    (differentiableAt_const _) (s.schwartzHoloAt_globF h)) (SchwartzHoloAt.smul_fun
    (differentiableAt_const _) (s.schwartzHoloAt_errC h0))) ?_
  refine SchwartzHoloAt.smul_fun (by fun_prop (disch := assumption)) ?_
  exact SchwartzHoloAt.comp (g := fun w : ℂ => -w⁻¹ - 1) (s.schwartzHoloAt_errC hS)
    (by fun_prop (disch := assumption))

/-- **Identity theorem for Schwartz families on preconnected open sets.** -/
private lemma schwartz_eqOn_of_preconnected {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {F G : ℂ → 𝓢(E8, ℂ)} (hF : ∀ w ∈ U, SchwartzHoloAt F w) (hG : ∀ w ∈ U, SchwartzHoloAt G w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (heq : F =ᶠ[𝓝 w₀] G) : ∀ w ∈ U, F w = G w := by
  intro w hw
  ext x
  have hd : ∀ {H : ℂ → 𝓢(E8, ℂ)} {w : ℂ}, SchwartzHoloAt H w →
      DifferentiableAt ℂ (fun w => H w x) w := fun h => by
    simpa only [iteratedFDeriv_zero_apply] using h 0 x (fun _ => 0)
  have hf : DifferentiableOn ℂ (fun w => F w x) U := fun w hw =>
    (hd (hF w hw)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w => G w x) U := fun w hw =>
    (hd (hG w hw)).differentiableWithinAt
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hc
    hw₀ (heq.mono fun w hw => by simp only [hw]) hw

/-- `U₂` on the strip: `G(w) = -s F(w) + πi U₂T(w) + w⁻⁴ e(S•w + 1)`. -/
private def Sector.u2G (s : Sector) (w : ℂ) : 𝓢(E8, ℂ) :=
  (-s.sign) • s.globF w + (π * I) • s.u2T w + (w ^ 4)⁻¹ • eC (-w⁻¹ + 1)

private lemma Sector.schwartzHoloAt_u2G (s : Sector) {w₀ : ℂ} (hw : w₀ ∈ hiStrip) :
    SchwartzHoloAt s.u2G w₀ := by
  have h0 : 0 < w₀.im := by linarith [hw.1]
  have hw0 : w₀ ≠ 0 := fun e => by rw [e, Complex.zero_im] at h0; exact lt_irrefl _ h0
  have hw4 : w₀ ^ 4 ≠ 0 := pow_ne_zero 4 hw0
  have hS : 0 < (-w₀⁻¹ + 1).im := by
    have := (neg_inv_re_im w₀).2
    rw [Complex.add_im, Complex.one_im, add_zero, this]
    exact div_pos h0 (by nlinarith [sq_nonneg w₀.re])
  refine SchwartzHoloAt.add (SchwartzHoloAt.add (SchwartzHoloAt.smul_fun
    (differentiableAt_const _) (s.schwartzHoloAt_globF (by linarith [hw.1])))
    (SchwartzHoloAt.smul_fun (differentiableAt_const _) (s.schwartzHoloAt_u2T hw))) ?_
  refine SchwartzHoloAt.smul_fun (by fun_prop (disch := assumption)) ?_
  exact SchwartzHoloAt.comp (g := fun w : ℂ => -w⁻¹ + 1) (schwartzHoloAt_eC hS)
    (by fun_prop (disch := assumption))

private lemma Sector.u2G_eq_u2V (s : Sector) {w : ℂ} (hw : w ∈ hiStrip ∩ omegaS) :
    s.u2G w = s.u2V w := by
  rw [Sector.u2V, s.u2_formula hw, Sector.u2G, eC]

/-- `Ω_S + 1`. -/
private def omegaS1 : Set ℂ := (fun w => -1 + w) ⁻¹' omegaS

private lemma isOpen_omegaS : IsOpen omegaS :=
  (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball

private lemma convex_omegaS : Convex ℝ omegaS :=
  (convex_halfSpace_im_gt _).inter (convex_ball _ _)

private lemma mem_omegaS1 {w : ℂ} : w ∈ omegaS1 ↔ w - 1 ∈ omegaS := by
  rw [omegaS1, Set.mem_preimage, neg_add_eq_sub]

/-- On `hiStrip ∩ (Ω_S + 1)`, `G(w) = s V(w - 1) + R(w - 1)` (row 3 of the `T`-law). -/
private lemma Sector.u2G_eq_shift (s : Sector) {w : ℂ} (hw : w ∈ hiStrip ∩ omegaS1) :
    s.u2G w = s.sign • s.u2V (w - 1) + s.u2R (w - 1) := by
  have hU : IsOpen (hiStrip ∩ omegaS1) :=
    isOpen_hiStrip.inter (isOpen_omegaS.preimage (by fun_prop))
  have hc : IsPreconnected (hiStrip ∩ omegaS1) :=
    (convex_hiStrip.inter (convex_omegaS.translate_preimage_right (-1))).isPreconnected
  have hV : IsOpen (hiStrip ∩ omegaS ∩ omegaS1) := (isOpen_hiStrip.inter isOpen_omegaS).inter
    (isOpen_omegaS.preimage (by fun_prop))
  set w₀ : ℂ := 1 / 2 + (23 / 20 : ℂ) * I
  have hm : ∀ z : ℂ, z.re ^ 2 + (z.im - 5 / 7) ^ 2 < (5 / 7) ^ 2 → 7 / 10 < z.im → z ∈ omegaS :=
    fun z h1 h2 => by
      refine ⟨h2, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have key : ‖z - (5 / 7 : ℂ) * I‖ ^ 2 = z.re ^ 2 + (z.im - 5 / 7) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [key]; exact h1)
  have hw₀ : w₀ ∈ hiStrip ∩ omegaS ∩ omegaS1 := by
    refine ⟨⟨⟨by simp [w₀]; norm_num, by simp [w₀], by simp [w₀]; norm_num⟩,
      hm _ (by simp [w₀]; norm_num) (by simp [w₀]; norm_num)⟩, mem_omegaS1.mpr
        (hm _ (by simp [w₀]; norm_num) (by simp [w₀]; norm_num))⟩
  refine schwartz_eqOn_of_preconnected hU hc (fun z hz => s.schwartzHoloAt_u2G hz.1)
    (G := fun w => s.sign • s.u2V (w - 1) + s.u2R (w - 1)) (fun z hz => ?_) (w₀ := w₀)
    ⟨hw₀.1.1, hw₀.2⟩ ?_ w hw
  · have hz1 := mem_omegaS1.mp hz.2
    exact SchwartzHoloAt.add (SchwartzHoloAt.smul_fun (differentiableAt_const _)
      (SchwartzHoloAt.comp (g := fun w : ℂ => w - 1) (s.schwartzHoloAt_u2V hz1) (by fun_prop)))
      (SchwartzHoloAt.comp (g := fun w : ℂ => w - 1) (s.schwartzHoloAt_u2R hz1.1)
        (by fun_prop))
  · filter_upwards [hV.mem_nhds hw₀] with z hz
    have h1 := mem_omegaS1.mp hz.2
    rw [s.u2G_eq_u2V hz.1, ← s.u2V_add_one h1 (by rw [sub_add_cancel]; exact hz.1.2),
      sub_add_cancel]

end U2Shift

/-! ### Section 5G: the detoured strip operator near `Re τ = 0`

`u2T` is holomorphic only on the open strip `0 < Re τ < 1`: its kernels have a pole at `z = τ`
and the rays sit on `Re z = 0`. Near `Re τ = 0` the height-`1` operator with both rays detoured
to `Re z = -1/3` up to height `Ytop` continues it holomorphically. -/

section StripDetour

/-- `φ` with the axis segment `i (1, Ytop)` cut out. -/
private def axisCut (Ytop : ℝ) (φ : ℍ → ℂ) : ℍ → ℂ := fun z =>
  if z.re = 0 ∧ 1 < z.im ∧ z.im < Ytop then 0 else φ z

private lemma axisCut_bot (Ytop : ℝ) (φ : ℍ → ℂ) (t : ℝ) :
    axisCut Ytop φ (ofComplex ((t : ℂ) + I)) = φ (ofComplex ((t : ℂ) + I)) := by
  have him : (ofComplex ((t : ℂ) + I)).im = 1 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)]; simp
  simp [axisCut, him]

private lemma axisCut_left (Ytop : ℝ) (φ : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    axisCut Ytop φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) =
      φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) := by
  have hre : (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)).re = -1 / 3 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht)]; simp
  have hne : (-1 / 3 : ℝ) ≠ 0 := by norm_num
  simp [axisCut, hre, hne]

private lemma axisCut_top {Ytop : ℝ} (hYtop0 : 0 < Ytop) (φ : ℍ → ℂ) (t : ℝ) :
    axisCut Ytop φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) =
      φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) := by
  have him : (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)).im = Ytop := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hYtop0)]; simp
  simp [axisCut, him]

private lemma axisCut_ray_gt {Ytop : ℝ} (hYtop0 : 0 < Ytop) (φ : ℍ → ℂ) {u : ℝ}
    (hu : Ytop < u) :
    axisCut Ytop φ (ofComplex (I * (u : ℂ))) = φ (ofComplex (I * (u : ℂ))) := by
  have him : (ofComplex (I * (u : ℂ))).im = u := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hYtop0.trans hu)]; simp
  simp [axisCut, him, not_lt.mpr hu.le]

private lemma axisCut_ray_lt (Ytop : ℝ) (φ : ℍ → ℂ) {u : ℝ} (hu1 : 1 < u) (hu2 : u < Ytop) :
    axisCut Ytop φ (ofComplex (I * (u : ℂ))) = 0 := by
  have hre : (ofComplex (I * (u : ℂ))).re = 0 := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using zero_lt_one.trans hu1)]; simp
  have him : (ofComplex (I * (u : ℂ))).im = u := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using zero_lt_one.trans hu1)]; simp
  simp [axisCut, hre, him, hu1, hu2]

/-- The both-detoured operator is the vertically-detoured one of the cut kernel plus the three
segments of the upper detour. -/
private lemma TrectDetourBothVal_one_eq (s : Sector) {Ytop C : ℝ} (hYtop : 1 < Ytop)
    {φ g3 : ℍ → ℂ}
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ u ∈ Set.Ioi Ytop, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (y : E8) :
    TrectDetourBothVal s 1 Ytop φ g3 (‖y‖ ^ 2) =
      TrectDetourVertVal s 1 Ytop (axisCut Ytop φ) g3 (‖y‖ ^ 2) +
        (-(∫ t in (-1 / 3 : ℝ)..0, φ (ofComplex ((t : ℂ) + I)) *
            cexp (π * I * ((t : ℂ) + I) * ((‖y‖ ^ 2 : ℝ) : ℂ))) +
          I * (∫ t in (1 : ℝ)..Ytop, φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
            cexp (π * I * ((-1 / 3 : ℂ) + (t : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ))) +
          ∫ t in (-1 / 3 : ℝ)..0, φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
            cexp (π * I * ((t : ℂ) + (Ytop : ℂ) * I) * ((‖y‖ ^ 2 : ℝ) : ℂ))) := by
  have hYtop0 : 0 < Ytop := zero_lt_one.trans hYtop
  simp only [TrectDetourBothVal, TrectDetourVertVal, TvertDetourVal, TupDetourVal, TupVal,
    inv_one, Complex.ofReal_one, one_mul]
  have hbot_c : (∫ t in (-1 / 3 : ℝ)..0,
      -s.sign * (((t : ℂ) + I) ^ 4)⁻¹ * axisCut Ytop φ (ofComplex ((t : ℂ) + I)) *
        cexp (π * I * -((t : ℂ) + I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
      ∫ t in (-1 / 3 : ℝ)..0,
        -s.sign * (((t : ℂ) + I) ^ 4)⁻¹ * φ (ofComplex ((t : ℂ) + I)) *
          cexp (π * I * -((t : ℂ) + I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t _ => by rw [axisCut_bot]
  have hleft_c : (∫ t in (1 : ℝ)..Ytop,
      -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
        axisCut Ytop φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
        cexp (π * I * -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
      ∫ t in (1 : ℝ)..Ytop,
        -s.sign * (((-1 / 3 : ℂ) + (t : ℂ) * I) ^ 4)⁻¹ *
          φ (ofComplex ((-1 / 3 : ℂ) + (t : ℂ) * I)) *
          cexp (π * I * -((-1 / 3 : ℂ) + (t : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hYtop.le] at ht
      rw [axisCut_left Ytop φ (zero_lt_one.trans_le ht.1)]
  have htop_c : (∫ t in (-1 / 3 : ℝ)..0,
      -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
        axisCut Ytop φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
        cexp (π * I * -((t : ℂ) + (Ytop : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
      ∫ t in (-1 / 3 : ℝ)..0,
        -s.sign * (((t : ℂ) + (Ytop : ℂ) * I) ^ 4)⁻¹ *
          φ (ofComplex ((t : ℂ) + (Ytop : ℂ) * I)) *
          cexp (π * I * -((t : ℂ) + (Ytop : ℂ) * I)⁻¹ * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t _ => by rw [axisCut_top hYtop0]
  have hray_v : (∫ u in Set.Ioi Ytop,
      ((u : ℂ) ^ 4)⁻¹ * axisCut Ytop φ (ofComplex (I * (u : ℂ))) *
        cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) =
      ∫ u in Set.Ioi Ytop,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (-π * ((‖y‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [axisCut_ray_gt hYtop0 φ hu]
  have hray_u : (∫ t in Set.Ioi (1 : ℝ),
      axisCut Ytop φ (ofComplex (I * (t : ℂ))) *
        cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) =
      ∫ t in Set.Ioi Ytop,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 Ytop ∪ Set.Ioi Ytop :=
      (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
    have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by rw [ae_iff]; simp
    have hzero_Ioc : (∫ t in Set.Ioc 1 Ytop,
        axisCut Ytop φ (ofComplex (I * (t : ℂ))) *
          cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) = 0 := by
      rw [setIntegral_congr_ae measurableSet_Ioc (g := fun _ => (0 : ℂ)) ?_]
      · simp
      · filter_upwards [hne] with t hnt ht
        rw [axisCut_ray_lt Ytop φ ht.1 (lt_of_le_of_ne ht.2 hnt), zero_mul]
    have hint_Ioc : IntegrableOn (fun t : ℝ =>
        axisCut Ytop φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)))
        (Set.Ioc 1 Ytop) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioc 1 Ytop)).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hnt
      rw [axisCut_ray_lt Ytop φ ht.1 (lt_of_le_of_ne ht.2 hnt), zero_mul]
    have hint_Ioi : IntegrableOn (fun t : ℝ =>
        axisCut Ytop φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)))
        (Set.Ioi Ytop) volume := by
      refine ((integrableOn_exp_mul_Ioi (a := -π) (by linarith [Real.pi_pos]) Ytop).const_mul
        C).mono' ?_ ?_
      · refine (hray_meas.congr ?_).mul
          ((Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
            ).aestronglyMeasurable)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (axisCut_ray_gt hYtop0 φ ht).symm
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [axisCut_ray_gt hYtop0 φ ht, norm_mul, Complex.norm_exp]
        have hre : (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)).re = -π * t * ‖y‖ ^ 2 := by
          rw [show (-π * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) = ((-π * t * ‖y‖ ^ 2 : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_re]
        rw [hre]
        have he1 : Real.exp (-π * t * ‖y‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have := mul_nonneg (mul_pos Real.pi_pos (hYtop0.trans ht)).le (sq_nonneg ‖y‖)
            linarith)
        calc ‖φ (ofComplex (I * (t : ℂ)))‖ * Real.exp (-π * t * ‖y‖ ^ 2)
            ≤ (C * Real.exp (-π * t)) * 1 :=
              mul_le_mul (hray_bd t ht) he1 (Real.exp_pos _).le
                ((norm_nonneg _).trans (hray_bd t ht))
          _ = C * Real.exp (-π * t) := mul_one _
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_Ioc hint_Ioi, hzero_Ioc, zero_add]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [axisCut_ray_gt hYtop0 φ ht]
  rw [hbot_c, hleft_c, htop_c, hray_v, hray_u]; ring

/-- Schwartz-space constructor for the both-detoured operator at height `1`. -/
private lemma exists_schwartzMap_TrectDetourBoth_one (s : Sector) {Ytop C : ℝ}
    (hYtop : 1 < Ytop) (hC : 0 ≤ C) {φ g3 : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc 1 Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc 1 Ytop, ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ u ∈ Set.Ioi Ytop, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + I))‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectDetourBothVal s 1 Ytop φ g3 (‖x‖ ^ 2)) ∧ Radial f := by
  have hYtop0 : 0 < Ytop := zero_lt_one.trans hYtop
  have hnorm_u : ∀ z : ℂ, |z.re| ≤ 1 / 3 → 0 ≤ z.im → z.im ≤ Ytop → ‖z‖ ≤ 1 / 3 + Ytop := by
    intro z hre hz1 hz2
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = |z.re| + z.im := by rw [abs_of_nonneg hz1]
      _ ≤ 1 / 3 + Ytop := by linarith
  obtain ⟨fUB, hUB, hUBr, -, -⟩ := exists_schwartzMap_seg (γ := fun t : ℝ => (t : ℂ) + I)
    (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
    (by norm_num) zero_lt_one hC hbot_meas hbot_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simp)
    (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp) (by simpa using hYtop.le))
  obtain ⟨fUL, hUL, hULr, -, -⟩ := exists_schwartzMap_seg
    (γ := fun t : ℝ => (-1 / 3 : ℂ) + (t : ℂ) * I)
    (a := 1) (b := Ytop) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
    hYtop.le zero_lt_one hC hleft_meas hleft_bd
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable
    (fun t ht => by simpa using ht.1.le)
    (fun t ht => hnorm_u _ (by simp; norm_num) (by simpa using (zero_lt_one.trans ht.1).le)
      (by simpa using ht.2))
  obtain ⟨fUT, hUT, hUTr, -, -⟩ := exists_schwartzMap_seg
    (γ := fun t : ℝ => (t : ℂ) + (Ytop : ℂ) * I)
    (a := -1 / 3) (b := 0) (lam := 1) (Mγ := 1 / 3 + Ytop) (C := C)
    (by norm_num) zero_lt_one hC htop_meas htop_bd
    (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    (fun _ _ => by simpa using hYtop.le)
    (fun t ht => hnorm_u _ (by simp [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simpa using hYtop0.le) (by simp))
  have hne : ∀ᵐ (t : ℝ) ∂volume, t ≠ Ytop := by rw [ae_iff]; simp
  obtain ⟨-, -, -, fV, hV, hVr, -⟩ := exists_schwartzMap_TrectDetourVert s (Y := 1) (Ytop := Ytop)
    (C := C) zero_lt_one (by simpa using hYtop) hC (φ := axisCut Ytop φ) (g3 := g3)
    (by simpa [axisCut_bot] using hbot_meas)
    (fun t ht => by simpa [axisCut_bot] using hbot_bd t ht)
    (by
      simp only [inv_one]
      refine hleft_meas.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (axisCut_left Ytop φ (zero_lt_one.trans ht.1)).symm)
    (fun t ht => by
      simp only [inv_one] at ht
      rw [axisCut_left Ytop φ (zero_lt_one.trans ht.1)]; exact hleft_bd t ht)
    (by simpa [axisCut_top hYtop0] using htop_meas)
    (fun t ht => by simpa [axisCut_top hYtop0] using htop_bd t ht)
    (by
      rw [min_eq_right hYtop.le]
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 Ytop ∪ Set.Ioi Ytop :=
        (Set.Ioc_union_Ioi_eq_Ioi hYtop.le).symm
      rw [hunion]
      refine aestronglyMeasurable_union_iff.mpr ⟨?_, ?_⟩
      · refine aestronglyMeasurable_zero.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hnt
        exact (axisCut_ray_lt Ytop φ ht.1 (lt_of_le_of_ne ht.2 hnt)).symm
      · refine hray_meas.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (axisCut_ray_gt hYtop0 φ ht).symm)
    (by
      rw [min_eq_right hYtop.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with u hu hnu
      rcases lt_or_gt_of_ne hnu with hlt | hgt
      · rw [axisCut_ray_lt Ytop φ hu hlt, norm_zero]; positivity
      · rw [axisCut_ray_gt hYtop0 φ hgt]; exact hray_bd u hgt)
    (by simpa using hg3_meas) (fun t ht => by simpa using hg3_bd t ht)
  refine ⟨fV + (-fUB + (I : ℂ) • fUL + fUT), fun x => ?_, fun x y hxy => ?_⟩
  · simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, hV, hUB, hUL, hUT]
    rw [TrectDetourBothVal_one_eq s hYtop hray_meas hray_bd x]
  · simp only [add_apply, neg_apply, smul_apply, hVr x y hxy, hUBr x y hxy, hULr x y hxy,
      hUTr x y hxy]


/-- Denominator bounds for `τ` near the axis and `z` on the left detour (or above it). -/
private lemma exists_denom_detour {R : ℝ} (hR : 2 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R → ∀ z : ℍ,
      (z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∨
        (-1 / 3 ≤ z.re ∧ z.re ≤ 0 ∧ R + 1 ≤ z.im)) → DenomLowerBound c τ z := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_denom_bounds_compact_z (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (K_z := boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1))
    (by norm_num) ((isCompact_boxSet one_pos).union (isCompact_boxSet one_pos))
    (fun z hz => by rcases hz with hz | hz <;> linarith [hz.2.2.1])
    (fun τ ha hb hy z hz γ => hi_detour_orbit_disjoint (abs_le.mpr ⟨by linarith, hb⟩) hy
      (Ytop := τ.im + 1) (by linarith) z (by
        rcases hz with hz | hz
        · exact Or.inl (le_antisymm hz.2.2.2 hz.2.2.1)
        · exact Or.inr (Or.inl ⟨le_antisymm hz.2.1 hz.1, hz.2.2.1⟩)) γ)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_denom_bounds_compact_tau
    (K_τ := boxSet (-2 / 25) (2 / 25) (11 / 10) R)
    (isCompact_boxSet (by norm_num)) (fun τ hτ => by linarith [hτ.2.2.1])
    (a₂ := -1 / 3) (b₂ := 0) (y₂ := R + 1) (by linarith)
    (fun τ hτ z _ _ hy γ => hi_detour_orbit_disjoint (abs_le.mpr ⟨by linarith [hτ.1], hτ.2.1⟩)
      hτ.2.2.1 (Ytop := R + 1) (by linarith [hτ.2.2.2]) z (Or.inr (Or.inr hy)) γ)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun τ hre h1 h2 z hz => ?_⟩
  obtain ⟨ha, hb⟩ := abs_le.mp hre
  rcases hz with hz | ⟨e1, e2, e3⟩
  · exact (h₁ τ (by linarith) hb h1 z hz).mono (min_le_left _ _)
  · exact (h₂ τ ⟨by linarith, hb, h1, h2⟩ z e1 e2 e3).mono (min_le_right _ _)

/-- The bounds a strip kernel needs near `Re τ = 0`: on the height-`1` line under `S`, and
`O(e^{-π Im z})` on the left detour and above it. -/
private def StripKer.DetourBd (k : StripKer) : Prop :=
  (∀ T : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖k.K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C) ∧
  (∀ R : ℝ, 2 ≤ R → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R →
      ∀ z : ℍ, (z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∨
        (-1 / 3 ≤ z.re ∧ z.re ≤ 0 ∧ R + 1 ≤ z.im)) → ‖k.K τ z‖ ≤ C * Real.exp (-π * z.im))

private lemma H2_line_bd_any (a b T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖H2 τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := boxSet (-1) 1 1 1) (by norm_num) (isCompact_boxSet one_pos)
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ _ _ hy z hz γ =>
      orbit_disjoint_of_im_between_hi hy (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]) γ)
  set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40
  refine ⟨M / c, by positivity, fun τ hre1 hre2 him1 _ x hx1 hx2 => ?_⟩
  rw [H2_z_S_smul, ofComplex_line one_pos]
  set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hzre : z.re = x := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
  have hzim : z.im = 1 := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
  have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
  have key := H2_norm_mul_den hc (by linarith : (1 : ℝ) / 2 ≤ τ.im)
    (hD τ hre1 hre2 him1 z hz)
  have hexp_pos := Real.exp_pos (2 * π * τ.im)
  have k0 : 0 ≤ ‖H2 τ z‖ * c * Real.exp (2 * π * z.im) := by positivity
  have k1 : ‖H2 τ z‖ * c * Real.exp (2 * π * τ.im) ≤ M * Real.exp (2 * π * τ.im) := by
    nlinarith
  rw [le_div_iff₀ hc]
  exact le_of_mul_le_mul_right k1 hexp_pos

private lemma PS_line_bd_any (a b T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im → τ.im ≤ T →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖PS τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  have hSim : ∀ z ∈ boxSet (-1) 1 1 1, 1 / 2 ≤ (ModularGroup.S • z).im := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have hzim : z.im = 1 := le_antisymm h4 h3
    rw [← UpperHalfPlane.coe_im, coe_S_smul, (neg_inv_re_im _).2, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re, hzim]
    have : z.re ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := (fun z : ℍ => ModularGroup.S • z) '' boxSet (-1) 1 1 1) (by norm_num)
    ((isCompact_boxSet one_pos).image continuous_S_smul')
    (fun z ⟨w, hw, hwz⟩ => hwz ▸ hSim w hw)
    (fun τ _ _ hy z ⟨w, hw, hwz⟩ γ => hwz ▸
      S_line_one_orbit_disjoint hy (le_antisymm hw.2.2.2 hw.2.2.1) γ)
  set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)
  have hN : 0 < N := by positivity
  refine ⟨N * Real.exp (π * T) / c, by positivity, fun τ h1 h2 h3 h4 x hx1 hx2 => ?_⟩
  rw [ofComplex_line one_pos]
  set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hzre : z.re = x := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
  have hzim : z.im = 1 := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
  have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
  have key := PS_bound_core hc hCI hpsiI (by linarith : (1 : ℝ) / 2 ≤ τ.im) (hSim z hz)
    (hD τ h1 h2 h3 _ ⟨z, hz, rfl⟩)
  have e1 : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) := by
    rw [← Real.exp_add]; congr 1; ring
  have hT : Real.exp (π * τ.im) ≤ Real.exp (π * T) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hz1 : Real.exp (-π * (ModularGroup.S • z).im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, (ModularGroup.S • z).im_pos])
  rw [le_div_iff₀ hc]
  calc ‖PS τ (ModularGroup.S • z)‖ * c
      = ‖PS τ (ModularGroup.S • z)‖ * (c * Real.exp (-2 * π * τ.im)) *
          Real.exp (2 * π * τ.im) := by
        rw [mul_assoc, mul_assoc, e1, mul_one]
    _ ≤ N * Real.exp (-π * τ.im) * Real.exp (-π * (ModularGroup.S • z).im) *
          Real.exp (2 * π * τ.im) := by gcongr
    _ = N * (Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im)) *
          Real.exp (-π * (ModularGroup.S • z).im) := by ring
    _ ≤ N * Real.exp (π * T) * 1 := by rw [e2]; gcongr
    _ = N * Real.exp (π * T) := mul_one _

private lemma h2StripKer_detourBd : h2StripKer.DetourBd := by
  refine ⟨fun T => ?_, fun R hR => ?_⟩
  · obtain ⟨C, hC, h⟩ := H2_line_bd_any (-2 / 25) (2 / 25) T
    refine ⟨C, hC, fun τ hre h1 h2 x hx1 hx2 => ?_⟩
    obtain ⟨ha, hb⟩ := abs_le.mp hre
    exact h τ (by linarith) hb h1 h2 x hx1 hx2
  · obtain ⟨c, hc, hD⟩ := exists_denom_detour hR
    set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40
    refine ⟨M * Real.exp (2 * π * R) / c, by positivity, fun τ hre h1 h2 z hz => ?_⟩
    have key := H2_norm_mul_den hc (by linarith : (1 : ℝ) / 2 ≤ τ.im) (hD τ hre h1 h2 z hz)
    change ‖H2 τ z‖ ≤ _
    have hT : Real.exp (2 * π * τ.im) ≤ Real.exp (2 * π * R) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hz2 : Real.exp (π * z.im) ≤ Real.exp (2 * π * z.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, z.im_pos])
    have he : Real.exp (π * z.im) * Real.exp (-π * z.im) = 1 := by
      rw [← Real.exp_add]; simp
    have hH := norm_nonneg (H2 τ z)
    have s1 : ‖H2 τ z‖ * c * Real.exp (π * z.im) ≤
        ‖H2 τ z‖ * c * Real.exp (2 * π * z.im) :=
      mul_le_mul_of_nonneg_left hz2 (by positivity)
    have s2 : ‖H2 τ z‖ * c * Real.exp (2 * π * z.im) ≤
        ‖H2 τ z‖ * (c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))) := by
      have : 0 ≤ ‖H2 τ z‖ * c * Real.exp (2 * π * τ.im) := by positivity
      nlinarith
    have s3 : M * Real.exp (2 * π * τ.im) ≤ M * Real.exp (2 * π * R) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc ‖H2 τ z‖ * c = ‖H2 τ z‖ * c * (Real.exp (π * z.im) * Real.exp (-π * z.im)) := by
          rw [he, mul_one]
      _ = (‖H2 τ z‖ * c * Real.exp (π * z.im)) * Real.exp (-π * z.im) := by ring
      _ ≤ (M * Real.exp (2 * π * R)) * Real.exp (-π * z.im) := by
          have key' : ‖H2 τ z‖ * (c * (Real.exp (2 * π * τ.im) + Real.exp (2 * π * z.im))) ≤
              M * Real.exp (2 * π * τ.im) := key
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = M * Real.exp (2 * π * R) * Real.exp (-π * z.im) := by ring

private lemma psStripKer_detourBd : psStripKer.DetourBd := by
  refine ⟨fun T => ?_, fun R hR => ?_⟩
  · obtain ⟨C, hC, h⟩ := PS_line_bd_any (-2 / 25) (2 / 25) T
    refine ⟨C, hC, fun τ hre h1 h2 x hx1 hx2 => ?_⟩
    obtain ⟨ha, hb⟩ := abs_le.mp hre
    exact h τ (by linarith) hb h1 h2 x hx1 hx2
  · obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
    obtain ⟨c, hc, hD⟩ := exists_denom_detour hR
    set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)
    have hN : 0 < N := by positivity
    refine ⟨N * Real.exp (π * R) / c, by positivity, fun τ hre h1 h2 z hz => ?_⟩
    have hzim : 1 ≤ z.im := by
      rcases hz with (hz | hz) | hz
      · exact hz.2.2.1
      · exact hz.2.2.1
      · linarith [hz.2.2]
    have key := PS_bound_core hc hCI hpsiI (by linarith : (1 : ℝ) / 2 ≤ τ.im)
      (by linarith : (1 : ℝ) / 2 ≤ z.im) (hD τ hre h1 h2 z hz)
    change ‖PS τ z‖ ≤ _
    have e1 : Real.exp (-2 * π * τ.im) * Real.exp (2 * π * τ.im) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im) = Real.exp (π * τ.im) := by
      rw [← Real.exp_add]; congr 1; ring
    have hT : Real.exp (π * τ.im) ≤ Real.exp (π * R) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    calc ‖PS τ z‖ * c
        = ‖PS τ z‖ * (c * Real.exp (-2 * π * τ.im)) * Real.exp (2 * π * τ.im) := by
          rw [mul_assoc, mul_assoc, e1, mul_one]
      _ ≤ N * Real.exp (-π * τ.im) * Real.exp (-π * z.im) * Real.exp (2 * π * τ.im) := by
          gcongr
      _ = N * (Real.exp (-π * τ.im) * Real.exp (2 * π * τ.im)) * Real.exp (-π * z.im) := by
          ring
      _ ≤ N * Real.exp (π * R) * Real.exp (-π * z.im) := by rw [e2]; gcongr


private lemma StripKer.continuousAt_K_comp (k : StripKer) {τ : ℍ} {f : ℝ → ℂ} {x : ℝ}
    (hf : ContinuousAt f x) (hz : 0 < (f x).im)
    (hdisj : ∀ γ : SL(2, ℤ), (⟨f x, hz⟩ : ℍ) ≠ γ • τ) :
    ContinuousAt (fun y => k.K τ (ofComplex (f y))) x :=
  (k.diff_z hdisj).continuousAt.comp_of_eq hf rfl

private lemma StripKer.differentiableOn_K_tau (k : StripKer) {z : ℍ} {U : Set ℂ}
    (hU : ∀ w ∈ U, 0 < w.im ∧ ∀ γ : SL(2, ℤ), z ≠ γ • ofComplex w) :
    DifferentiableOn ℂ (fun w => k.K (ofComplex w) z) U := fun w hw => by
  have hd := k.diff_tau (hU w hw).2
  have hc : ((ofComplex w : ℍ) : ℂ) = w := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hU w hw).1]
  rw [hc] at hd
  exact hd.differentiableWithinAt

private lemma ofComplex_add_I (y : ℝ) : ofComplex ((y : ℂ) + I) = ⟨(y : ℂ) + I, by simp⟩ :=
  UpperHalfPlane.ext (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)])

private lemma ofComplex_left_third {y : ℝ} (hy : 0 < y) :
    ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I) = ⟨(-1 / 3 : ℂ) + (y : ℂ) * I, by simpa using hy⟩ :=
  UpperHalfPlane.ext (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy)])

/-- The pointwise data of the detoured operator of a strip kernel, uniform for `τ` near the
axis with `Im τ ≤ R`. -/
private lemma StripKer.detour_data (k : StripKer) (hk : k.DetourBd) {R : ℝ} (hR : 2 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → τ.im ≤ R →
      AEStronglyMeasurable (fun x : ℝ => k.K τ (ofComplex ((x : ℂ) + I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)) ∧
      (∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖k.K τ (ofComplex ((x : ℂ) + I))‖ ≤ C) ∧
      AEStronglyMeasurable (fun y : ℝ => k.K τ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
        (volume.restrict (Set.Ioc 1 (R + 1))) ∧
      (∀ y ∈ Set.Ioc 1 (R + 1), ‖k.K τ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C) ∧
      AEStronglyMeasurable (fun x : ℝ => k.K τ (ofComplex ((x : ℂ) + ((R + 1 : ℝ) : ℂ) * I)))
        (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)) ∧
      (∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
        ‖k.K τ (ofComplex ((x : ℂ) + ((R + 1 : ℝ) : ℂ) * I))‖ ≤ C) ∧
      AEStronglyMeasurable (fun u : ℝ => k.K τ (ofComplex (I * (u : ℂ))))
        (volume.restrict (Set.Ioi (R + 1))) ∧
      (∀ u ∈ Set.Ioi (R + 1), ‖k.K τ (ofComplex (I * (u : ℂ)))‖ ≤ C * Real.exp (-π * u)) ∧
      AEStronglyMeasurable (fun x : ℝ => k.g3 τ (ofComplex ((x : ℂ) + I)))
        (volume.restrict (Set.Icc (-1) 1)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖k.g3 τ (ofComplex ((x : ℂ) + I))‖ ≤ C) := by
  obtain ⟨C₂, hC₂, h₂⟩ := hk.1 R
  obtain ⟨C₁, hC₁, h₁⟩ := hk.2 R hR
  refine ⟨max C₁ (2 * ‖k.c‖ * C₂), lt_max_of_lt_left hC₁, fun τ hre him hR' => ?_⟩
  have hdisj : ∀ z : ℍ, (z.im = 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ R + 1 ≤ z.im) →
      ∀ γ : SL(2, ℤ), z ≠ γ • τ := fun z hz γ =>
    hi_detour_orbit_disjoint hre him (by linarith) z hz γ
  have hpos : ∀ {a b : ℝ}, 0 < b → 0 < ((a : ℂ) + (b : ℂ) * I).im := fun hb => by simpa using hb
  have htopH : ∀ y : ℝ, ofComplex ((y : ℂ) + ((R + 1 : ℝ) : ℂ) * I) =
      ⟨(y : ℂ) + ((R + 1 : ℝ) : ℂ) * I, hpos (by linarith)⟩ := fun y =>
    UpperHalfPlane.ext (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hpos (by linarith))])
  have hbox : ∀ z : ℍ, z ∈ boxSet (-1 / 3) 0 1 1 ∪ boxSet (-1 / 3) (-1 / 3) 1 (R + 1) ∨
      (-1 / 3 ≤ z.re ∧ z.re ≤ 0 ∧ R + 1 ≤ z.im) → ‖k.K τ z‖ ≤ max C₁ (2 * ‖k.c‖ * C₂) := by
    intro z hz
    have he : Real.exp (-π * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, z.im_pos])
    refine (h₁ τ hre him hR' z hz).trans ?_
    calc C₁ * Real.exp (-π * z.im) ≤ C₁ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact le_max_left _ _
  refine ⟨?_, fun x hx => ?_, ?_, fun y hy => ?_, ?_, fun x hx => ?_, ?_, fun u hu => ?_, ?_,
    fun x hx => ?_⟩
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    exact k.continuousAt_K_comp (f := fun y : ℝ => (y : ℂ) + I)
      (by fun_prop : Continuous fun y : ℝ => (y : ℂ) + I).continuousAt (by simp)
      (hdisj _ (Or.inl (by simp)))
  · rw [ofComplex_add_I]
    refine hbox _ (Or.inl (Or.inl ?_))
    exact ⟨by simp; linarith [hx.1], by simpa using hx.2, by simp, by simp⟩
  · refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioc
    have hy1 : 1 < y := hy.1
    exact (k.continuousAt_K_comp (f := fun y : ℝ => (-1 / 3 : ℂ) + (y : ℂ) * I)
      (by fun_prop : Continuous fun y : ℝ => (-1 / 3 : ℂ) + (y : ℂ) * I).continuousAt
      (by simp; linarith)
      (hdisj _ (Or.inr (Or.inl ⟨by simp, by simp; linarith⟩)))).continuousWithinAt
  · have hy1 : 1 < y := hy.1
    rw [ofComplex_left_third (by linarith)]
    refine hbox _ (Or.inl (Or.inr ?_))
    exact ⟨by simp, by simp, by simp; linarith, by simpa using hy.2⟩
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun y => ?_)
    exact k.continuousAt_K_comp (f := fun y : ℝ => (y : ℂ) + ((R + 1 : ℝ) : ℂ) * I)
      (by fun_prop : Continuous fun y : ℝ => (y : ℂ) + ((R + 1 : ℝ) : ℂ) * I).continuousAt
      (hpos (by linarith)) (hdisj _ (Or.inr (Or.inr (by simp))))
  · rw [htopH]
    refine hbox _ (Or.inr ⟨?_, ?_, ?_⟩)
    · simp; linarith [hx.1]
    · simpa using hx.2
    · simp
  · refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioi
    have hu1 : R + 1 < u := hu
    exact (k.continuousAt_K_comp (f := fun u : ℝ => I * (u : ℂ))
      (by fun_prop : Continuous fun u : ℝ => I * (u : ℂ)).continuousAt (by simp; linarith)
      (hdisj _ (Or.inr (Or.inr (by simp; linarith))))).continuousWithinAt
  · have hu1 : R + 1 < u := hu
    have hu0 : (0 : ℝ) < u := by linarith
    rw [ofComplex_I_mul hu0]
    refine (h₁ τ hre him hR' _ (Or.inr ⟨by simp; norm_num, by simp, by simp; linarith⟩)).trans ?_
    simp only [imPt_im]
    gcongr; exact le_max_left _ _
  · have h := k.aestronglyMeasurable_g3_line_one him
    simp only [Complex.ofReal_one, one_mul] at h
    exact h
  · have h := k.norm_g3_line_le hx.1 hx.2 (h₂ τ hre him hR' x hx.1 hx.2)
    simp only [Complex.ofReal_one, one_mul] at h
    exact h.trans (le_max_right _ _)

/-- The detoured height-`1` Schwartz function of a strip kernel, for `τ` near the axis. -/
private lemma StripKer.exists_schwartz_detour (k : StripKer) (hk : k.DetourBd) (s : Sector)
    {R : ℝ} (hR : 2 ≤ R) {τ : ℍ} (hre : |τ.re| ≤ 2 / 25) (him : 11 / 10 ≤ τ.im)
    (hR' : τ.im ≤ R) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = TrectDetourBothVal s 1 (R + 1) (k.K τ) (k.g3 τ) (‖x‖ ^ 2)) ∧ Radial f := by
  obtain ⟨C, hC, h⟩ := k.detour_data hk hR
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h τ hre him hR'
  exact exists_schwartzMap_TrectDetourBoth_one s (by linarith) hC.le h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- The detoured strip family near the axis with top height `R + 1` (`0` off its box). -/
private def StripKer.detT (k : StripKer) (hk : k.DetourBd) (s : Sector) (R : ℝ) (τ : ℂ) :
    𝓢(E8, ℂ) :=
  if h : 2 ≤ R ∧ |τ.re| ≤ 2 / 25 ∧ 11 / 10 ≤ τ.im ∧ τ.im ≤ R then
    (k.exists_schwartz_detour hk s h.1 (τ := ofComplex τ)
      (by rw [(ofComplex_re_im (by linarith [h.2.2.1])).1]; exact h.2.1)
      (by rw [(ofComplex_re_im (by linarith [h.2.2.1])).2]; exact h.2.2.1)
      (by rw [(ofComplex_re_im (by linarith [h.2.2.1])).2]; exact h.2.2.2)).choose
  else 0

private lemma StripKer.detT_apply (k : StripKer) (hk : k.DetourBd) (s : Sector) {R : ℝ}
    {τ : ℂ} (h : 2 ≤ R ∧ |τ.re| ≤ 2 / 25 ∧ 11 / 10 ≤ τ.im ∧ τ.im ≤ R) (x : E8) :
    k.detT hk s R τ x =
      TrectDetourBothVal s 1 (R + 1) (k.K (ofComplex τ)) (k.g3 (ofComplex τ)) (‖x‖ ^ 2) := by
  unfold StripKer.detT
  split_ifs with h'
  · generalize_proofs hh
    exact hh.choose_spec.1 x
  · exact absurd h h'

private lemma StripKer.detT_radial (k : StripKer) (hk : k.DetourBd) (s : Sector) {R : ℝ}
    {τ : ℂ} (h : 2 ≤ R ∧ |τ.re| ≤ 2 / 25 ∧ 11 / 10 ≤ τ.im ∧ τ.im ≤ R) :
    Radial (k.detT hk s R τ) := by
  unfold StripKer.detT
  split_ifs with h'
  · generalize_proofs hh
    exact hh.choose_spec.2
  · exact absurd h h'


private lemma StripKer.schwartzHoloAt_detT (k : StripKer) (hk : k.DetourBd) (s : Sector)
    {R : ℝ} (hR : 2 ≤ R) {w₀ : ℂ} (hre₀ : |w₀.re| < 2 / 25) (him₀ : 11 / 10 < w₀.im)
    (hR₀ : w₀.im < R) : SchwartzHoloAt (k.detT hk s R) w₀ := by
  intro q x v
  let N : Set ℂ := {w | |w.re| < 2 / 25 ∧ 11 / 10 < w.im ∧ w.im < R}
  have hN : IsOpen N :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hN w₀ ⟨hre₀, him₀, hR₀⟩
  obtain ⟨C, hC, hdat⟩ := k.detour_data hk hR
  have hreg : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), w ∈ N := fun w hw =>
    hball (by rwa [show 2 * (ε / 2) = ε by ring] at hw)
  have hof_coe : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ((ofComplex w : ℍ) : ℂ) = w := by
    intro w hw
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith [(hreg w hw).2.1])]
  have hτ : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)),
      0 < w.im ∧ |(ofComplex w).re| ≤ 2 / 25 ∧ 11 / 10 ≤ (ofComplex w).im ∧
        (ofComplex w).im ≤ R := by
    intro w hw
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    have hre : (ofComplex w).re = w.re := by rw [← UpperHalfPlane.coe_re, hof_coe w hw]
    have him : (ofComplex w).im = w.im := by rw [← UpperHalfPlane.coe_im, hof_coe w hw]
    exact ⟨by linarith, by rw [hre]; linarith, by rw [him]; linarith, by rw [him]; linarith⟩
  have hdisj : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), ∀ z : ℍ,
      (z.im = 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ R + 1 ≤ z.im) →
        ∀ γ : SL(2, ℤ), z ≠ γ • ofComplex w := by
    intro w hw z hz γ
    obtain ⟨-, h1, h2, h3⟩ := hτ w hw
    exact hi_detour_orbit_disjoint h1 h2 (by linarith) z hz γ
  have hdat' : ∀ w ∈ Metric.ball w₀ (2 * (ε / 2)), _ := fun w hw =>
    hdat (ofComplex w) (hτ w hw).2.1 (hτ w hw).2.2.1 (hτ w hw).2.2.2
  refine differentiableAt_TrectDetourBoth_one_deriv s (Ytop := R + 1) (C := C)
    (r := ε / 2) (by linarith) hC.le (half_pos hε) (w₀ := w₀)
    (φ := fun w => k.K (ofComplex w)) (g3 := fun w => k.g3 (ofComplex w))
    (F := k.detT hk s R) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q x v
  · intro w hw y
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    exact k.detT_apply hk s ⟨hR, h1.le, h2.le, h3.le⟩ y
  · exact fun w hw => (hdat' w hw).1
  · intro y _
    refine k.differentiableOn_K_tau fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inl (by rw [ofComplex_add_I]; simp))⟩
  · exact fun w hw => (hdat' w hw).2.1
  · exact fun w hw => (hdat' w hw).2.2.1
  · intro y hy
    have hy1 : 1 < y := hy.1
    refine k.differentiableOn_K_tau fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inl ?_))⟩
    rw [ofComplex_left_third (by linarith)]
    exact ⟨by simp, by simp; linarith⟩
  · exact fun w hw => (hdat' w hw).2.2.2.1
  · exact fun w hw => (hdat' w hw).2.2.2.2.1
  · intro y _
    refine k.differentiableOn_K_tau fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inr ?_))⟩
    rw [ofComplex_line (by linarith)]
    simp
  · exact fun w hw => (hdat' w hw).2.2.2.2.2.1
  · exact fun w hw => (hdat' w hw).2.2.2.2.2.2.1
  · intro u hu
    have hu1 : R + 1 < u := hu
    refine k.differentiableOn_K_tau fun w hw =>
      ⟨(hτ w hw).1, hdisj w hw _ (Or.inr (Or.inr ?_))⟩
    rw [ofComplex_I_mul (by linarith)]
    simp [imPt]; linarith
  · exact fun w hw => (hdat' w hw).2.2.2.2.2.2.2.1
  · exact fun w hw => (hdat' w hw).2.2.2.2.2.2.2.2.1
  · intro y _ w hw
    have hd := k.differentiableAt_g3_tau (τ := ofComplex w) (z := ⟨(y : ℂ) + I, by simp⟩)
      (S_line_one_orbit_disjoint (hτ w hw).2.2.1 (by simp))
    rw [hof_coe w hw] at hd
    rw [ofComplex_add_I]
    exact hd.differentiableWithinAt
  · exact fun w hw => (hdat' w hw).2.2.2.2.2.2.2.2.2

/-- Right of the axis the detour changes nothing: the region between the axis and `Re z = -1/3`
holds no point of the orbit of `τ`. -/
private lemma StripKer.detour_eq_plain (k : StripKer) (s : Sector) {τ : ℍ} (h0 : 0 < τ.re)
    (hre : τ.re ≤ 2 / 25) (him : 11 / 10 ≤ τ.im) {Ytop : ℝ} (hYtop : τ.im < Ytop)
    (g : ℍ → ℂ) {r2 : ℝ} (hr2 : 0 ≤ r2) :
    TrectDetourBothVal s 1 Ytop (k.K τ) g r2 = TrectVal s 1 (k.K τ) g r2 := by
  obtain ⟨C, hC, hbd⟩ := k.ray_bd (a := τ.re) (b := τ.re) (T := τ.im) h0 (by linarith)
  have hre' : |τ.re| ≤ 2 / 25 := abs_le.mpr ⟨by linarith, hre⟩
  obtain ⟨hintV, hintU⟩ := integrableOn_ray_integrands (C := C) hr2
    (k.aestronglyMeasurable_ray him (strip_re_ne_int h0 (by linarith))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu1
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      exact hbd τ le_rfl le_rfl him le_rfl u hu0 hu1)
  have hintV' : IntegrableOn (fun u : ℝ =>
      ((u : ℂ) ^ 4)⁻¹ * k.K τ (ofComplex (I * (u : ℂ))) * cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (Set.Ioi (1 : ℝ)⁻¹) volume := by rwa [inv_one]
  have hYtop1 : (1 : ℝ)⁻¹ < Ytop := by rw [inv_one]; linarith
  have hV : IsOpen (centerHi \ {(τ : ℂ)}) := isOpen_centerHi.sdiff isClosed_singleton
  have hsub : ∀ {y₁ y₂ : ℝ}, 10 / 11 < y₁ →
      Set.Icc (-1 / 3 : ℝ) 0 ×ℂ Set.Icc y₁ y₂ ⊆ centerHi \ {(τ : ℂ)} := by
    intro y₁ y₂ hy w hw
    refine ⟨box_sub_centerHi hy hw, fun h => ?_⟩
    have : w.re = τ.re := by rw [Set.mem_singleton_iff.mp h]; rfl
    linarith [hw.1.2]
  have hdiff : DifferentiableOn ℂ (fun w => k.K τ (ofComplex w))
      ((centerHi \ {(τ : ℂ)}) \ ((∅ : Finset ℂ) : Set ℂ)) := fun z hz => by
    have hz' := hz.1
    have hz0 : 0 < z.im := by linarith [hz'.1.2]
    let zz : ℍ := ⟨z, hz0⟩
    have hd := k.diff_z (τ := τ) (z := zz) fun γ heq =>
      hz'.2 (by
        have := orbit_in_center_rect_hi hre' him (w := zz) hz'.1.1 hz'.1.2 heq
        rw [Set.mem_singleton_iff, ← this])
    exact hd.differentiableWithinAt
  have e1 := TvertDetourVal_eq_TvertVal s one_pos hYtop1 r2 hV (hsub (by norm_num)) (by simp)
    hdiff (by simp) hintV'
  have e2 := TupDetourVal_eq_TupVal (Y := 1) (Ytop := Ytop) (by linarith) r2 hV
    (hsub (by norm_num)) (by simp) hdiff (by simp) hintU
  unfold TrectDetourBothVal TrectVal TraysVal
  rw [e1, e2]

private lemma StripKer.detT_eq_hiT (k : StripKer) (hk : k.DetourBd) (s : Sector) {R : ℝ}
    (hR : 2 ≤ R) {w : ℂ} (h0 : 0 < w.re) (hre : w.re < 2 / 25) (him : 11 / 10 ≤ w.im)
    (hR' : w.im < R) : k.detT hk s R w = k.hiT s w := by
  ext x
  obtain ⟨e1, e2⟩ := ofComplex_re_im (τ := w) (by linarith)
  rw [k.detT_apply hk s ⟨hR, abs_le.mpr ⟨by linarith, hre.le⟩, him, hR'.le⟩ x,
    k.hiT_apply s ⟨him, h0, by linarith⟩ x]
  exact k.detour_eq_plain s (by rw [e1]; exact h0) (by rw [e1]; exact hre.le)
    (by rw [e2]; exact him) (by rw [e2]; linarith) _ (by positivity)

/-- The detoured families for two top heights agree (identity theorem). -/
private lemma StripKer.detT_eq_detT (k : StripKer) (hk : k.DetourBd) (s : Sector) {R R' : ℝ}
    (hR : 2 ≤ R) (hR' : 2 ≤ R') {w : ℂ} (hre : |w.re| < 2 / 25) (him : 11 / 10 < w.im)
    (h1 : w.im < R) (h2 : w.im < R') : k.detT hk s R w = k.detT hk s R' w := by
  have hm : ∀ w ∈ Set.Ioo (-2 / 25 : ℝ) (2 / 25) ×ℂ Set.Ioo (11 / 10 : ℝ) (min R R'),
      |w.re| < 2 / 25 ∧ 11 / 10 < w.im ∧ w.im < R ∧ w.im < R' := by
    intro w ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨abs_lt.mpr ⟨by linarith, a2⟩, b1, b2.trans_le (min_le_left _ _),
      b2.trans_le (min_le_right _ _)⟩
  refine schwartz_eqOn_box (a' := 1 / 50) (b' := 1 / 25) (y₁' := 6 / 5) (y₂' := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (le_min (by linarith) (by linarith))
    (by norm_num) (by norm_num)
    (fun w hw => k.schwartzHoloAt_detT hk s hR (hm w hw).1 (hm w hw).2.1 (hm w hw).2.2.1)
    (fun w hw => k.schwartzHoloAt_detT hk s hR' (hm w hw).1 (hm w hw).2.1 (hm w hw).2.2.2)
    (fun w ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => by
      rw [k.detT_eq_hiT hk s hR (by linarith) (by linarith) (by linarith) (by linarith),
        k.detT_eq_hiT hk s hR' (by linarith) (by linarith) (by linarith) (by linarith)])
    w ⟨⟨by linarith [(abs_lt.mp hre).1], (abs_lt.mp hre).2⟩, ⟨him, lt_min h1 h2⟩⟩

/-- The detoured strip family near the axis: `|Re τ| < 2/25`, `Im τ > 11/10`. -/
private def StripKer.hiTD (k : StripKer) (hk : k.DetourBd) (s : Sector) (τ : ℂ) :
    𝓢(E8, ℂ) :=
  k.detT hk s (max 2 (τ.im + 1)) τ

private lemma StripKer.hiTD_eq_detT (k : StripKer) (hk : k.DetourBd) (s : Sector) {R : ℝ}
    (hR : 2 ≤ R) {w : ℂ} (hre : |w.re| < 2 / 25) (him : 11 / 10 < w.im) (h1 : w.im < R) :
    k.hiTD hk s w = k.detT hk s R w :=
  k.detT_eq_detT hk s (le_max_left _ _) hR hre him
    (lt_max_of_lt_right (by linarith)) h1

private lemma StripKer.schwartzHoloAt_hiTD (k : StripKer) (hk : k.DetourBd) (s : Sector)
    {w₀ : ℂ} (hre₀ : |w₀.re| < 2 / 25) (him₀ : 11 / 10 < w₀.im) :
    SchwartzHoloAt (k.hiTD hk s) w₀ := by
  have hR : (2 : ℝ) ≤ w₀.im + 2 := by linarith
  refine (k.schwartzHoloAt_detT hk s hR hre₀ him₀ (by linarith)).congr ?_
  have hN : IsOpen {w : ℂ | |w.re| < 2 / 25 ∧ 11 / 10 < w.im ∧ w.im < w₀.im + 2} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  filter_upwards [hN.mem_nhds ⟨hre₀, him₀, by linarith⟩] with w ⟨h1, h2, h3⟩
  exact (k.hiTD_eq_detT hk s hR h1 h2 h3).symm

private lemma StripKer.hiTD_eq_hiT (k : StripKer) (hk : k.DetourBd) (s : Sector) {w : ℂ}
    (h0 : 0 < w.re) (hre : w.re < 2 / 25) (him : 11 / 10 < w.im) :
    k.hiTD hk s w = k.hiT s w :=
  k.detT_eq_hiT hk s (le_max_left _ _) h0 hre him.le (lt_max_of_lt_right (by linarith))


/-- The region `W = {Im > 11/10, -2/25 < Re < 1}` of the continued strip family. -/
private def wStrip : Set ℂ := {w | 11 / 10 < w.im ∧ -2 / 25 < w.re ∧ w.re < 1}

private lemma isOpen_wStrip : IsOpen wStrip :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

private lemma convex_wStrip : Convex ℝ wStrip := by
  have e : wStrip = {w : ℂ | 11 / 10 < w.im} ∩ ({w : ℂ | -2 / 25 < w.re} ∩ {w : ℂ | w.re < 1}) :=
    rfl
  rw [e]
  exact (convex_halfSpace_im_gt _).inter
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))

private lemma hiStrip_subset_wStrip : hiStrip ⊆ wStrip := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1, by linarith, h3⟩

/-- The strip family continued across `Re τ = 0`: detoured for `|Re τ| < 2/25`. -/
private def StripKer.hiW (k : StripKer) (hk : k.DetourBd) (s : Sector) (τ : ℂ) : 𝓢(E8, ℂ) :=
  if |τ.re| < 2 / 25 then k.hiTD hk s τ else k.hiT s τ

private lemma StripKer.hiW_eq_hiT (k : StripKer) (hk : k.DetourBd) (s : Sector) {w : ℂ}
    (hw : w ∈ hiStrip) : k.hiW hk s w = k.hiT s w := by
  unfold StripKer.hiW
  split_ifs with h
  · exact k.hiTD_eq_hiT hk s hw.2.1 (abs_lt.mp h).2 hw.1
  · rfl

private lemma StripKer.schwartzHoloAt_hiW (k : StripKer) (hk : k.DetourBd) (s : Sector)
    {w₀ : ℂ} (hw₀ : w₀ ∈ wStrip) : SchwartzHoloAt (k.hiW hk s) w₀ := by
  by_cases h : |w₀.re| < 2 / 25
  · refine (k.schwartzHoloAt_hiTD hk s h hw₀.1).congr ?_
    have hN : IsOpen {w : ℂ | |w.re| < 2 / 25} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
    filter_upwards [hN.mem_nhds h] with w hw
    simp only [StripKer.hiW, show |w.re| < 2 / 25 from hw, ↓reduceIte]
  · have h2 : 2 / 25 ≤ w₀.re := by
      by_contra hc
      exact h (abs_lt.mpr ⟨by linarith [hw₀.2.1], by linarith⟩)
    have hs : w₀ ∈ hiStrip := ⟨hw₀.1, by linarith, hw₀.2.2⟩
    refine (k.schwartzHoloAt_hiT s hs).congr ?_
    filter_upwards [isOpen_hiStrip.mem_nhds hs] with w hw
    exact (k.hiW_eq_hiT hk s hw).symm

/-- `U₂`'s operator family continued to `W`. -/
private def Sector.u2TW : Sector → ℂ → 𝓢(E8, ℂ)
  | .plus => fun τ => (τ ^ 2) • Sector.plus.hiP .B τ +
      (-(2 * I / π) * τ) • Sector.plus.hiP .A τ +
      (2 * I / π) • h2StripKer.hiW h2StripKer_detourBd .plus τ
  | .minus => fun τ => (2 * I / π) • psStripKer.hiW psStripKer_detourBd .minus τ

private lemma Sector.u2TW_eq_u2T (s : Sector) {w : ℂ} (hw : w ∈ hiStrip) :
    s.u2TW w = s.u2T w := by
  cases s
  · simp only [Sector.u2TW, Sector.u2T, h2StripKer.hiW_eq_hiT _ _ hw]
  · simp only [Sector.u2TW, Sector.u2T, psStripKer.hiW_eq_hiT _ _ hw]

private lemma Sector.schwartzHoloAt_u2TW (s : Sector) {w₀ : ℂ} (hw₀ : w₀ ∈ wStrip) :
    SchwartzHoloAt s.u2TW w₀ := by
  have him : 11 / 10 < w₀.im := hw₀.1
  intro q x v
  cases s
  · simp only [Sector.u2TW, iteratedFDeriv_schwartz_add, iteratedFDeriv_schwartz_smul]
    exact (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) w₀).mul
      (Sector.plus.differentiableAt_hiP (p := .B) (by decide) him q x v)).add
      ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => -(2 * I / π) * w) w₀).mul
      (Sector.plus.differentiableAt_hiP (p := .A) (by decide) him q x v))).add
      ((differentiableAt_const _).mul
        (h2StripKer.schwartzHoloAt_hiW h2StripKer_detourBd .plus hw₀ q x v))
  · simp only [Sector.u2TW, iteratedFDeriv_schwartz_smul]
    exact (differentiableAt_const _).mul
      (psStripKer.schwartzHoloAt_hiW psStripKer_detourBd .minus hw₀ q x v)

/-- `U₂` on `W`: `G(w) = -s F(w) + πi U₂T(w) + w⁻⁴ e(S•w + 1)` with the continued `U₂T`. -/
private def Sector.u2GW (s : Sector) (w : ℂ) : 𝓢(E8, ℂ) :=
  (-s.sign) • s.globF w + (π * I) • s.u2TW w + (w ^ 4)⁻¹ • eC (-w⁻¹ + 1)

private lemma Sector.u2GW_eq_u2G (s : Sector) {w : ℂ} (hw : w ∈ hiStrip) :
    s.u2GW w = s.u2G w := by
  rw [Sector.u2GW, Sector.u2G, s.u2TW_eq_u2T hw]

private lemma Sector.schwartzHoloAt_u2GW (s : Sector) {w₀ : ℂ} (hw : w₀ ∈ wStrip) :
    SchwartzHoloAt s.u2GW w₀ := by
  have h0 : 0 < w₀.im := by linarith [hw.1]
  have hw0 : w₀ ≠ 0 := fun e => by rw [e, Complex.zero_im] at h0; exact lt_irrefl _ h0
  have hw4 : w₀ ^ 4 ≠ 0 := pow_ne_zero 4 hw0
  have hS : 0 < (-w₀⁻¹ + 1).im := by
    have := (neg_inv_re_im w₀).2
    rw [Complex.add_im, Complex.one_im, add_zero, this]
    exact div_pos h0 (by nlinarith [sq_nonneg w₀.re])
  refine SchwartzHoloAt.add (SchwartzHoloAt.add (SchwartzHoloAt.smul_fun
    (differentiableAt_const _) (s.schwartzHoloAt_globF (by linarith [hw.1])))
    (SchwartzHoloAt.smul_fun (differentiableAt_const _) (s.schwartzHoloAt_u2TW hw))) ?_
  refine SchwartzHoloAt.smul_fun (by fun_prop (disch := assumption)) ?_
  exact SchwartzHoloAt.comp (g := fun w : ℂ => -w⁻¹ + 1) (schwartzHoloAt_eC hS)
    (by fun_prop (disch := assumption))

/-- On `W ∩ Ω_S` the continued `U₂` is `V` (identity theorem from `hiStrip ∩ Ω_S`). -/
private lemma Sector.u2GW_eq_u2V (s : Sector) {w : ℂ} (hw : w ∈ wStrip ∩ omegaS) :
    s.u2GW w = s.u2V w := by
  have hU : IsOpen (wStrip ∩ omegaS) := isOpen_wStrip.inter isOpen_omegaS
  have hc : IsPreconnected (wStrip ∩ omegaS) := (convex_wStrip.inter convex_omegaS).isPreconnected
  set w₀ : ℂ := 1 / 2 + (23 / 20 : ℂ) * I
  have hm : ∀ z : ℂ, z.re ^ 2 + (z.im - 5 / 7) ^ 2 < (5 / 7) ^ 2 → 7 / 10 < z.im → z ∈ omegaS :=
    fun z h1 h2 => by
      refine ⟨h2, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have key : ‖z - (5 / 7 : ℂ) * I‖ ^ 2 = z.re ^ 2 + (z.im - 5 / 7) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [key]; exact h1)
  have hw₀ : w₀ ∈ hiStrip ∩ omegaS :=
    ⟨⟨by simp [w₀]; norm_num, by simp [w₀], by simp [w₀]; norm_num⟩,
      hm _ (by simp [w₀]; norm_num) (by simp [w₀]; norm_num)⟩
  refine schwartz_eqOn_of_preconnected hU hc (fun z hz => s.schwartzHoloAt_u2GW hz.1)
    (fun z hz => s.schwartzHoloAt_u2V hz.2) (w₀ := w₀)
    ⟨hiStrip_subset_wStrip hw₀.1, hw₀.2⟩ ?_ w hw
  filter_upwards [(isOpen_hiStrip.inter isOpen_omegaS).mem_nhds hw₀] with z hz
  rw [s.u2GW_eq_u2G hz.1, s.u2G_eq_u2V hz]

end StripDetour

/-! ### Section 5H: `U₂` on all of `{Im τ > 7/10}`

On the window `Q = {Im > 7/10, -2/25 < Re < 1}`, `U₂` is the strip formula `u2GW` above `11/10`
and `V` or its row-3 shift below. Row 3 of the `T`-law, `U₂(w + 1) = s U₂(w) + R(w)`, holds on
`Q ∩ (Q - 1)`, and `U₂` is continued to every `Re` by that affine recurrence. -/

section U2Global

/-- Forward affine transport: `affFwd k z = U(z + k)` for `U(w + 1) = σ U(w) + R(w)`, `U = b`
at `z`. -/
private def affFwd (σ : ℂ) (R b : ℂ → 𝓢(E8, ℂ)) : ℕ → ℂ → 𝓢(E8, ℂ)
  | 0, z => b z
  | k + 1, z => σ • affFwd σ R b k z + R (z + k)

/-- Backward affine transport: `affBwd k z = U(z - k)` (uses `σ² = 1`). -/
private def affBwd (σ : ℂ) (R b : ℂ → 𝓢(E8, ℂ)) : ℕ → ℂ → 𝓢(E8, ℂ)
  | 0, z => b z
  | k + 1, z => σ • (affBwd σ R b k z - R (z - (k + 1)))

/-- The affine continuation of `b` from the window `0 ≤ Re < 1` to all of `ℂ`. -/
private def affExt (σ : ℂ) (R b : ℂ → 𝓢(E8, ℂ)) (w : ℂ) : 𝓢(E8, ℂ) :=
  if 0 ≤ ⌊w.re⌋ then affFwd σ R b ⌊w.re⌋.toNat (w - ⌊w.re⌋)
  else affBwd σ R b (-⌊w.re⌋).toNat (w - ⌊w.re⌋)

private lemma smul_smul_sign {σ : ℂ} (hσ : σ ^ 2 = 1) (f : 𝓢(E8, ℂ)) : σ • σ • f = f := by
  rw [smul_smul, ← sq, hσ, one_smul]

private lemma affExt_add_one {σ : ℂ} (hσ : σ ^ 2 = 1) (R b : ℂ → 𝓢(E8, ℂ)) (w : ℂ) :
    affExt σ R b (w + 1) = σ • affExt σ R b w + R w := by
  have hfl : ⌊(w + 1).re⌋ = ⌊w.re⌋ + 1 := by
    rw [Complex.add_re, Complex.one_re, Int.floor_add_one]
  have hz : w + 1 - ((⌊w.re⌋ + 1 : ℤ) : ℂ) = w - ⌊w.re⌋ := by push_cast; ring
  unfold affExt
  rw [hfl, hz]
  set n := ⌊w.re⌋ with hn
  set z := w - (n : ℂ) with hz_def
  by_cases h0 : 0 ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h0, show (n + 1).toNat = n.toNat + 1 by omega, affFwd]
    congr 2
    rw [hz_def, show ((n.toNat : ℕ) : ℂ) = (n : ℂ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]]
    ring
  · rw [ite_eq_right h0]
    have hk : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
    rw [hk, affBwd, smul_smul_sign hσ]
    have hzk : z - (((-(n + 1)).toNat : ℕ) + 1 : ℂ) = w := by
      have : (((-(n + 1)).toNat : ℕ) : ℂ) = ((-(n + 1) : ℤ) : ℂ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [this, hz_def]; push_cast; ring
    rw [hzk]
    by_cases h1 : 0 ≤ n + 1
    · have hn1 : n + 1 = 0 := by omega
      rw [ite_eq_left h1, show (n + 1).toNat = 0 by omega, show (-(n + 1)).toNat = 0 by omega,
        affFwd, affBwd, sub_add_cancel]
    · rw [ite_eq_right h1, sub_add_cancel]

private lemma affExt_of_re {σ : ℂ} (R b : ℂ → 𝓢(E8, ℂ)) {w : ℂ} (h0 : 0 ≤ w.re)
    (h1 : w.re < 1) : affExt σ R b w = b w := by
  have hfl : ⌊w.re⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  unfold affExt
  rw [hfl, ite_eq_left le_rfl]
  simp [affFwd]

private lemma affExt_eq_sub {σ : ℂ} (hσ : σ ^ 2 = 1) (R b : ℂ → 𝓢(E8, ℂ)) (w : ℂ) :
    affExt σ R b w = σ • (affExt σ R b (w + 1) - R w) := by
  rw [affExt_add_one hσ, add_sub_cancel_right, smul_smul_sign hσ]

/-- The window `Q = {Im > 7/10, -2/25 < Re < 1}`. -/
private def qReg : Set ℂ := {w | 7 / 10 < w.im ∧ -2 / 25 < w.re ∧ w.re < 1}

private lemma isOpen_qReg : IsOpen qReg :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

private lemma mem_omegaS_of_sq {z : ℂ} (h1 : 7 / 10 < z.im)
    (h2 : z.re ^ 2 + (z.im - 5 / 7) ^ 2 < (5 / 7) ^ 2) : z ∈ omegaS := by
  refine ⟨h1, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have key : ‖z - (5 / 7 : ℂ) * I‖ ^ 2 = z.re ^ 2 + (z.im - 5 / 7) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [key]; exact h2)

private lemma mem_omegaS_of {z : ℂ} (h1 : 7 / 10 < z.im) (h2 : z.im ≤ 11 / 10)
    (h3 : |z.re| ≤ 3 / 5) : z ∈ omegaS := by
  refine mem_omegaS_of_sq h1 ?_
  have hr : z.re ^ 2 ≤ 9 / 25 := by
    have := sq_abs z.re; nlinarith [abs_nonneg z.re]
  have hi : (z.im - 5 / 7) ^ 2 ≤ (27 / 70) ^ 2 := by nlinarith
  nlinarith

private lemma omegaS_re {z : ℂ} (hz : z ∈ omegaS) : |z.re| < 5 / 7 := by
  have h := hz.2
  rw [Metric.mem_ball, dist_eq_norm] at h
  have := Complex.abs_re_le_norm (z - (5 / 7 : ℂ) * I)
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
] at this
  norm_num at this
  linarith

/-- The window values of `U₂`. -/
private def Sector.u2Base (s : Sector) (w : ℂ) : 𝓢(E8, ℂ) :=
  if 11 / 10 < w.im then s.u2GW w
  else if w.re < 1 / 2 then s.u2V w else s.sign • s.u2V (w - 1) + s.u2R (w - 1)

private lemma Sector.u2Base_eq_u2GW (s : Sector) {w : ℂ} (hw : w ∈ wStrip) :
    s.u2Base w = s.u2GW w := by
  rw [Sector.u2Base, ite_eq_left hw.1]

private lemma Sector.u2Base_eq_u2V (s : Sector) {w : ℂ} (hq : w ∈ qReg) (hw : w ∈ omegaS) :
    s.u2Base w = s.u2V w := by
  unfold Sector.u2Base
  split_ifs with h1 h2
  · exact s.u2GW_eq_u2V ⟨⟨h1, hq.2.1, hq.2.2⟩, hw⟩
  · rfl
  · push Not at h1 h2
    have hw1 : w - 1 ∈ omegaS := mem_omegaS_of (by simpa using hq.1) (by simpa using h1)
      (by rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith [hq.2.2])
    have := s.u2V_add_one hw1 (by rw [sub_add_cancel]; exact hw)
    rw [sub_add_cancel] at this
    exact this.symm

private lemma Sector.u2Base_eq_shift (s : Sector) {w : ℂ} (hq : w ∈ qReg) (hw : w ∈ omegaS1) :
    s.u2Base w = s.sign • s.u2V (w - 1) + s.u2R (w - 1) := by
  have hw1 := mem_omegaS1.mp hw
  have hre := abs_lt.mp (omegaS_re hw1)
  simp only [Complex.sub_re, Complex.one_re] at hre
  unfold Sector.u2Base
  split_ifs with h1 h2
  · rw [s.u2GW_eq_u2G ⟨h1, by linarith, hq.2.2⟩]
    exact s.u2G_eq_shift ⟨⟨h1, by linarith, hq.2.2⟩, hw⟩
  · push Not at h1
    have hw' : w ∈ omegaS := mem_omegaS_of hq.1 h1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    have := s.u2V_add_one hw1 (by rw [sub_add_cancel]; exact hw')
    rw [sub_add_cancel] at this
    exact this
  · rfl

private lemma Sector.schwartzHoloAt_u2Base (s : Sector) {w₀ : ℂ} (hq : w₀ ∈ qReg) :
    SchwartzHoloAt s.u2Base w₀ := by
  by_cases h1 : 11 / 10 < w₀.im
  · have hW : w₀ ∈ wStrip := ⟨h1, hq.2.1, hq.2.2⟩
    refine (s.schwartzHoloAt_u2GW hW).congr ?_
    filter_upwards [isOpen_wStrip.mem_nhds hW] with w hw
    exact (s.u2Base_eq_u2GW hw).symm
  · push Not at h1
    by_cases h2 : w₀.re < 3 / 5
    · have hS : w₀ ∈ omegaS :=
        mem_omegaS_of hq.1 h1 (abs_le.mpr ⟨by linarith [hq.2.1], h2.le⟩)
      refine (s.schwartzHoloAt_u2V hS).congr ?_
      filter_upwards [(isOpen_qReg.inter isOpen_omegaS).mem_nhds ⟨hq, hS⟩] with w hw
      exact (s.u2Base_eq_u2V hw.1 hw.2).symm
    · push Not at h2
      have hS1 : w₀ - 1 ∈ omegaS := mem_omegaS_of (by simpa using hq.1) (by simpa using h1)
        (by rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith [hq.2.2])
      have hO : IsOpen omegaS1 := isOpen_omegaS.preimage (by fun_prop)
      have hG : SchwartzHoloAt (fun w => s.sign • s.u2V (w - 1) + s.u2R (w - 1)) w₀ :=
        SchwartzHoloAt.add (SchwartzHoloAt.smul_fun (differentiableAt_const _)
          (SchwartzHoloAt.comp (g := fun w : ℂ => w - 1) (s.schwartzHoloAt_u2V hS1)
            (by fun_prop)))
          (SchwartzHoloAt.comp (g := fun w : ℂ => w - 1) (s.schwartzHoloAt_u2R hS1.1)
            (by fun_prop))
      refine hG.congr ?_
      filter_upwards [(isOpen_qReg.inter hO).mem_nhds ⟨hq, mem_omegaS1.mpr hS1⟩] with w hw
      exact (s.u2Base_eq_shift hw.1 hw.2).symm

/-- Row 3 of the `T`-law for the continued strip formula on `W ∩ (W - 1)`. -/
private lemma Sector.u2GW_add_one (s : Sector) {w : ℂ} (h1 : 11 / 10 < w.im)
    (h2 : -2 / 25 < w.re) (h3 : w.re < 0) :
    s.u2GW (w + 1) = s.sign • s.u2GW w + s.u2R w := by
  let Z : Set ℂ := {w | 11 / 10 < w.im} ∩ ({w | -2 / 25 < w.re} ∩ {w | w.re < 0})
  have hZo : IsOpen Z := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
  have hZc : Convex ℝ Z := (convex_halfSpace_im_gt _).inter
    ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
  have hW : ∀ z ∈ Z, z ∈ wStrip := fun z ⟨ha, hb, (hc : z.re < 0)⟩ => ⟨ha, hb, by linarith⟩
  have hW1 : ∀ z ∈ Z, z + 1 ∈ wStrip := fun z ⟨(ha : 11 / 10 < z.im), (hb : -2 / 25 < z.re),
      (hc : z.re < 0)⟩ => ⟨by simpa using ha, by simp; linarith, by simpa using hc⟩
  set w₀ : ℂ := -1 / 25 + (23 / 20 : ℂ) * I
  have hw₀re : w₀.re = -1 / 25 := by simp [w₀]
  have hw₀im : w₀.im = 23 / 20 := by simp [w₀]
  have hw₀ : w₀ ∈ Z := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, hw₀re, hw₀im] <;> norm_num
  have hw₀S : w₀ ∈ omegaS := mem_omegaS_of_sq (by rw [hw₀im]; norm_num)
    (by rw [hw₀re, hw₀im]; norm_num)
  refine schwartz_eqOn_of_preconnected hZo hZc.isPreconnected
    (F := fun z => s.u2GW (z + 1)) (G := fun z => s.sign • s.u2GW z + s.u2R z)
    (fun z hz => SchwartzHoloAt.comp (g := fun w : ℂ => w + 1) (s.schwartzHoloAt_u2GW (hW1 z hz))
      (by fun_prop))
    (fun z hz => SchwartzHoloAt.add (SchwartzHoloAt.smul_fun (differentiableAt_const _)
      (s.schwartzHoloAt_u2GW (hW z hz))) (s.schwartzHoloAt_u2R (by linarith [(hW z hz).1])))
    hw₀ ?_ w ⟨h1, h2, h3⟩
  filter_upwards [(hZo.inter isOpen_omegaS).mem_nhds ⟨hw₀, hw₀S⟩] with z hz
  obtain ⟨⟨(ha : 11 / 10 < z.im), (hb : -2 / 25 < z.re), (hc : z.re < 0)⟩, hzS⟩ := hz
  have hs : z + 1 ∈ hiStrip := ⟨by simpa using ha, by simp; linarith, by simpa using hc⟩
  have hs1 : z + 1 ∈ omegaS1 := mem_omegaS1.mpr (by rw [add_sub_cancel_right]; exact hzS)
  rw [s.u2GW_eq_u2G hs, s.u2G_eq_shift ⟨hs, hs1⟩, add_sub_cancel_right,
    s.u2GW_eq_u2V ⟨⟨ha, hb, by linarith⟩, hzS⟩]

private lemma Sector.u2Base_add_one (s : Sector) {w : ℂ} (hq : w ∈ qReg) (h3 : w.re < 0) :
    s.u2Base (w + 1) = s.sign • s.u2Base w + s.u2R w := by
  by_cases h1 : 11 / 10 < w.im
  · rw [s.u2Base_eq_u2GW ⟨h1, hq.2.1, by linarith⟩,
      s.u2Base_eq_u2GW ⟨by simpa using h1, by simp; linarith [hq.2.1], by simpa using h3⟩]
    exact s.u2GW_add_one h1 hq.2.1 h3
  · push Not at h1
    have hS : w ∈ omegaS := mem_omegaS_of hq.1 h1 (abs_le.mpr ⟨by linarith [hq.2.1], by linarith⟩)
    rw [s.u2Base_eq_u2V hq hS]
    unfold Sector.u2Base
    rw [ite_eq_right (by simpa using h1), ite_eq_right (by simp; linarith [hq.2.1]),
      add_sub_cancel_right]

/-- **`U₂` on `{Im > 7/10}`**: the affine continuation of the window values. -/
private def Sector.u2 (s : Sector) : ℂ → 𝓢(E8, ℂ) := affExt s.sign s.u2R s.u2Base

/-- **Row 3 of the `T`-law, everywhere:** `U₂(w + 1) = s U₂(w) + R(w)`. -/
private lemma Sector.u2_add_one (s : Sector) (w : ℂ) :
    s.u2 (w + 1) = s.sign • s.u2 w + s.u2R w :=
  affExt_add_one s.sign_sq _ _ w

private lemma Sector.u2_eq_u2Base (s : Sector) {w : ℂ} (hq : w ∈ qReg) : s.u2 w = s.u2Base w := by
  by_cases h0 : 0 ≤ w.re
  · exact affExt_of_re _ _ h0 hq.2.2
  · push Not at h0
    rw [Sector.u2, affExt_eq_sub s.sign_sq, affExt_of_re _ _ (by simp; linarith [hq.2.1])
      (by simp; linarith), s.u2Base_add_one hq h0, add_sub_cancel_right, smul_smul_sign s.sign_sq]

/-- `U₂` is holomorphic on `{Im > 7/10}`. -/
private lemma Sector.schwartzHoloAt_u2 (s : Sector) {w₀ : ℂ} (him : 7 / 10 < w₀.im) :
    SchwartzHoloAt s.u2 w₀ := by
  have key : ∀ m : ℤ, ∀ w : ℂ, 7 / 10 < w.im → -2 / 25 < w.re - m → w.re - m < 1 →
      SchwartzHoloAt s.u2 w := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro w h1 h2 h3
      simp only [Int.cast_zero, sub_zero] at h2 h3
      refine (s.schwartzHoloAt_u2Base ⟨h1, h2, h3⟩).congr ?_
      filter_upwards [isOpen_qReg.mem_nhds ⟨h1, h2, h3⟩] with z hz
      exact (s.u2_eq_u2Base hz).symm
    | succ k ih =>
      intro w h1 h2 h3
      have hprev := ih (w - 1) (by simpa using h1) (by simp; push_cast at h2; linarith)
        (by simp; push_cast at h3; linarith)
      have hG : SchwartzHoloAt (fun z => s.sign • s.u2 (z - 1) + s.u2R (z - 1)) w :=
        SchwartzHoloAt.add (SchwartzHoloAt.smul_fun (differentiableAt_const _)
          (SchwartzHoloAt.comp (g := fun z : ℂ => z - 1) hprev (by fun_prop)))
          (SchwartzHoloAt.comp (g := fun z : ℂ => z - 1) (s.schwartzHoloAt_u2R (by simpa using h1))
            (by fun_prop))
      refine hG.congr (Filter.Eventually.of_forall fun z => ?_)
      have := s.u2_add_one (z - 1)
      rw [sub_add_cancel] at this
      exact this.symm
    | pred k ih =>
      intro w h1 h2 h3
      have hprev := ih (w + 1) (by simpa using h1) (by simp; push_cast at h2; linarith)
        (by simp; push_cast at h3; linarith)
      have hG : SchwartzHoloAt (fun z => s.sign • (s.u2 (z + 1) - s.u2R z)) w := by
        intro q x v
        simp only [iteratedFDeriv_schwartz_smul, iteratedFDeriv_schwartz_sub]
        exact (differentiableAt_const _).mul
          (((SchwartzHoloAt.comp (g := fun z : ℂ => z + 1) hprev (by fun_prop)) q x v).sub
            (s.schwartzHoloAt_u2R h1 q x v))
      refine hG.congr (Filter.Eventually.of_forall fun z => ?_)
      exact (affExt_eq_sub s.sign_sq _ _ z).symm
  exact key ⌊w₀.re⌋ w₀ him (by linarith [Int.floor_le w₀.re])
    (by linarith [Int.lt_floor_add_one w₀.re])

/-- On `Ω_S`, `U₂ = V`, i.e. `U₂(w) = w⁻⁴ F(S•w + 1)` (row 2 of the `S`-law). -/
private lemma Sector.u2_eq_u2V (s : Sector) {w : ℂ} (hw : w ∈ omegaS) : s.u2 w = s.u2V w := by
  have hre := abs_lt.mp (omegaS_re hw)
  by_cases h : -2 / 25 < w.re
  · have hq : w ∈ qReg := ⟨hw.1, h, by linarith⟩
    rw [s.u2_eq_u2Base hq, s.u2Base_eq_u2V hq hw]
  · push Not at h
    have hq : w + 1 ∈ qReg := ⟨by simpa using hw.1, by simp; linarith, by simp; linarith⟩
    have hs1 : w + 1 ∈ omegaS1 := mem_omegaS1.mpr (by rw [add_sub_cancel_right]; exact hw)
    rw [Sector.u2, affExt_eq_sub s.sign_sq, ← Sector.u2, s.u2_eq_u2Base hq,
      s.u2Base_eq_shift hq hs1, add_sub_cancel_right, add_sub_cancel_right,
      smul_smul_sign s.sign_sq]

end U2Global

/-! ### Section 5I: the scalar 3-vector `(F, F(·+1), U₂)` and its global cocycle extension -/

section Cocycle

open scoped Matrix

/-- Scalar evaluation `f ↦ D^q f(x)(v)` of a Schwartz function. -/
private def evD (q : ℕ) (x : E8) (v : Fin q → E8) (f : 𝓢(E8, ℂ)) : ℂ :=
  iteratedFDeriv ℝ q f x v

private lemma matS_mulVec_three (σ a b c : ℂ) : matS σ *ᵥ ![a, b, c] = ![-σ * a, c, b] := by
  ext i; fin_cases i <;> simp [matS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matT_mulVec_three (σ a b c : ℂ) :
    matT σ *ᵥ ![a, b, c] = ![b, -a + 2 * b, 2 * a + σ * c] := by
  ext i; fin_cases i <;> simp [matT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The scalarized 3-vector `(F(w), F(w + 1), U₂(w))`. -/
private def Sector.cvec (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) (w : ℂ) : Fin 3 → ℂ :=
  ![evD q x v (s.globF w), evD q x v (s.globF (w + 1)), evD q x v (s.u2 w)]

/-- The scalarized `S`-inhomogeneity `E_s`. -/
private def Sector.cErr (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) (τ : ℍ) : ℂ :=
  evD q x v (s.errC τ)

private lemma Sector.sErr_eq_errC (s : Sector) (τ : ℍ) : s.sErr τ = s.errC τ := by
  simp only [Sector.sErr, Sector.errC, eC, ofComplex_neg_inv τ.im_pos,
    UpperHalfPlane.ofComplex_apply]

private lemma Sector.cErr_holo (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) :
    DifferentiableOn ℂ (s.cErr q x v ∘ ofComplex) upperHalfPlaneSet := by
  intro w hw
  have hw' : 0 < w.im := hw
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((s.schwartzHoloAt_errC hw') q x v).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with z hz
  simp only [Function.comp_apply, Sector.cErr, evD, coe_ofComplex (show 0 < z.im from hz)]

private lemma Sector.cvec_holo (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) (i : Fin 3) :
    DifferentiableOn ℂ (fun w : ℂ => s.cvec q x v (ofComplex w : ℂ) i)
      {w : ℂ | (7 / 10 : ℝ) < w.im} := by
  intro w hw
  have hw' : 7 / 10 < w.im := hw
  have h0 : 0 < w.im := by linarith
  have hd : DifferentiableAt ℂ (fun w : ℂ => s.cvec q x v w i) w := by
    fin_cases i
    · exact s.schwartzHoloAt_globF hw' q x v
    · exact SchwartzHoloAt.comp (g := fun z : ℂ => z + 1)
        (s.schwartzHoloAt_globF (by simpa using hw')) (by fun_prop) q x v
    · exact s.schwartzHoloAt_u2 hw' q x v
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds h0] with z hz
  rw [coe_ofComplex hz]

/-- The `S`-law of the 3-vector on `{Im τ, Im (S • τ) > 7/10}`. -/
private lemma Sector.cvec_S (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) (τ : ℍ)
    (h1 : 7 / 10 < τ.im) (h2 : 7 / 10 < (ModularGroup.S • τ).im) :
    ((τ : ℂ) ^ 4)⁻¹ • s.cvec q x v ((ModularGroup.S • τ : ℍ) : ℂ) =
      matS s.sign *ᵥ s.cvec q x v τ + cocycleSVec (s.cErr q x v) τ := by
  have hS := coe_S_smul τ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hw : (τ : ℂ) ∈ omegaS := mem_omegaS.mpr ⟨h1, by rw [← hS]; exact h2⟩
  have hw' : -(τ : ℂ)⁻¹ ∈ omegaS := mem_omegaS.mpr ⟨by rw [← hS]; exact h2, by simpa using h1⟩
  have r0 := congrArg (evD q x v) (s.globF_S h1 h2)
  have r1 := congrArg (evD q x v) (s.u2_eq_u2V hw)
  have r2 := congrArg (evD q x v) (s.u2_eq_u2V hw')
  simp only [evD, iteratedFDeriv_schwartz_smul, iteratedFDeriv_schwartz_add, Sector.u2V,
    s.sErr_eq_errC] at r0 r1 r2
  rw [show -(-(τ : ℂ)⁻¹)⁻¹ + 1 = (τ : ℂ) + 1 by simp] at r2
  simp only [Sector.cvec]; rw [matS_mulVec_three, hS]
  rw [hS] at r0
  ext i; fin_cases i
  · simp [cocycleSVec, Sector.cErr, evD, r0]
  · simp [cocycleSVec, evD, r1]
  · simp only [cocycleSVec, evD, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    simp only [Fin.reduceFinMk, Matrix.cons_val, r2, add_zero]
    field_simp

/-- The `T`-law of the 3-vector, everywhere on `ℍ`. -/
private lemma Sector.cvec_T (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) (τ : ℍ) :
    s.cvec q x v (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      matT s.sign *ᵥ s.cvec q x v τ + cocycleTVec 4 s.sign (s.cErr q x v) τ := by
  have hS := coe_S_smul τ
  have r1 := congrArg (evD q x v) (s.globF_eq_two_sub τ)
  have r2 := congrArg (evD q x v) (s.u2_add_one τ)
  simp only [evD, iteratedFDeriv_schwartz_smul, iteratedFDeriv_schwartz_add,
    iteratedFDeriv_schwartz_sub, Sector.u2R] at r1 r2
  simp only [Sector.cvec]; rw [matT_mulVec_three]
  have hc : (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.coe_vadd]; push_cast; ring
  have hc' : ((((-1 : ℝ) +ᵥ (ModularGroup.S • τ)) : ℍ) : ℂ) = -(τ : ℂ)⁻¹ - 1 := by
    rw [UpperHalfPlane.coe_vadd, hS]; push_cast; ring
  ext i; fin_cases i
  · simp [cocycleTVec, hc]
  · simp only [cocycleTVec, evD, hc, Pi.add_apply]
    simp only [Fin.reduceFinMk, Matrix.cons_val, add_zero]
    rw [show (τ : ℂ) + 1 + 1 = τ + 2 by ring]
    linear_combination r1
  · simp only [cocycleTVec, Sector.cErr, evD, hc, hc', Pi.add_apply]
    simp only [Fin.reduceFinMk, Matrix.cons_val, r2]
    ring

/-- **Global cocycle extension of `(F, F(·+1), U₂)`** (scalarized at `D^q(·)(x)(v)`): a holomorphic
3-vector on all of `ℍ`, equal to `(F, F(·+1), U₂)` on `{Im > 7/10}`, with the weight-4 `S`- and
`T`-cocycles everywhere. -/
private theorem Sector.exists_global_cocycle (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) :
    ∃ U : ℍ → Fin 3 → ℂ,
      (∀ τ : ℍ, 7 / 10 < τ.im → U τ = s.cvec q x v τ) ∧
      (∀ i : Fin 3, DifferentiableOn ℂ (fun w : ℂ => U (ofComplex w) i) upperHalfPlaneSet) ∧
      (∀ τ : ℍ, ((τ : ℂ) ^ 4)⁻¹ • U (ModularGroup.S • τ) =
        matS s.sign *ᵥ U τ + cocycleSVec (s.cErr q x v) τ) ∧
      (∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) =
        matT s.sign *ᵥ U τ + cocycleTVec 4 s.sign (s.cErr q x v) τ) :=
  global_cocycle_extension (k := 4) s.sign_sq (s.cErr_holo q x v)
    (U₀ := fun τ => s.cvec q x v τ) (s.cvec_holo q x v)
    (fun τ h1 h2 => s.cvec_S q x v τ h1 h2) (fun τ _ => s.cvec_T q x v τ)

end Cocycle

/-! ### Section 5J: bounds for the cocycle inhomogeneity -/

section ErrBound

private lemma norm_evD_le (q : ℕ) (x : E8) (v : Fin q → E8) (f : 𝓢(E8, ℂ)) :
    ‖evD q x v f‖ ≤ ‖iteratedFDeriv ℝ q f x‖ * ∏ i, ‖v i‖ :=
  (iteratedFDeriv ℝ q f x).le_opNorm v

private lemma eC_coe {w : ℂ} (hw : 0 < w.im) :
    (eC w : E8 → ℂ) = fun y => cexp (π * I * w * ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
  funext (eC_apply hw)

/-- Elementary estimates for `-τ⁻¹`: `‖-τ⁻¹‖ ≤ Im⁻¹`, `Im(-τ⁻¹)⁻¹ = ‖τ‖² / Im τ`. -/
private lemma negInv_est (τ : ℍ) :
    ‖-(τ : ℂ)⁻¹‖ ≤ τ.im⁻¹ ∧ (-(τ : ℂ)⁻¹).im⁻¹ = ‖(τ : ℂ)‖ ^ 2 / τ.im ∧
      ‖(((τ : ℂ) ^ 4)⁻¹)‖ ≤ τ.im⁻¹ ^ 4 := by
  have hb : 0 < τ.im := τ.im_pos
  have hab : τ.im ≤ ‖(τ : ℂ)‖ := by
    have := Complex.abs_im_le_norm (τ : ℂ); rwa [abs_of_pos (by simpa using hb)] at this
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_neg, norm_inv]; exact inv_anti₀ hb hab
  · rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq,
      UpperHalfPlane.coe_im, inv_div]
  · rw [norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hb hab) 4

/-- **`hE` for `global_cocycle_poly_bound`**, with the Schwartz weight `‖x‖ ^ p`. -/
private lemma Sector.exists_cErr_bound (s : Sector) (p q : ℕ) :
    ∃ (ME : ℝ) (dE : ℕ), 0 ≤ ME ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ),
      ‖x‖ ^ p * ‖s.cErr q x v τ‖ ≤
        ME * (∏ i, ‖v i‖) * (1 + ‖(τ : ℂ)‖) ^ (2 * dE) * (1 + τ.im⁻¹) ^ (2 * dE + 4) := by
  obtain ⟨C, d, hC, hbd⟩ := exists_gaussianComplex_poly_bound p q
  refine ⟨2 * C, d, by positivity, fun x v τ => ?_⟩
  set a := ‖(τ : ℂ)‖
  set b := τ.im⁻¹
  have hb0 : 0 ≤ b := inv_nonneg.mpr τ.im_pos.le
  have ha0 : 0 ≤ a := norm_nonneg _
  have hP : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  obtain ⟨hn, him, h4⟩ := negInv_est τ
  have hτ0 : 0 < (τ : ℂ).im := τ.im_pos
  have hw0 : 0 < (-(τ : ℂ)⁻¹).im := by
    have := (ModularGroup.S • τ).im_pos
    rw [← UpperHalfPlane.coe_im, coe_S_smul] at this; simpa [inv_neg] using this
  have hsplit : s.cErr q x v τ =
      s.sign * evD q x v (eC τ) + ((τ : ℂ) ^ 4)⁻¹ * evD q x v (eC (-(τ : ℂ)⁻¹)) := by
    simp only [Sector.cErr, Sector.errC, evD, iteratedFDeriv_schwartz_add,
      iteratedFDeriv_schwartz_smul]
  have hsign : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
  -- the two Gaussian pieces
  have g1 : ‖x‖ ^ p * ‖evD q x v (eC τ)‖ ≤ C * (1 + a) ^ d * (1 + b) ^ d * ∏ i, ‖v i‖ := by
    have := hbd (τ : ℂ) hτ0 x
    rw [← eC_coe hτ0] at this
    calc ‖x‖ ^ p * ‖evD q x v (eC τ)‖
        ≤ ‖x‖ ^ p * (‖iteratedFDeriv ℝ q (eC τ) x‖ * ∏ i, ‖v i‖) :=
          mul_le_mul_of_nonneg_left (norm_evD_le q x v _) (by positivity)
      _ = (‖x‖ ^ p * ‖iteratedFDeriv ℝ q (eC τ) x‖) * ∏ i, ‖v i‖ := by ring
      _ ≤ C * (1 + a) ^ d * (1 + b) ^ d * ∏ i, ‖v i‖ := by
          exact mul_le_mul_of_nonneg_right this hP
  have g2 : ‖x‖ ^ p * ‖evD q x v (eC (-(τ : ℂ)⁻¹))‖ ≤
      C * (1 + b) ^ d * (1 + a ^ 2 * b) ^ d * ∏ i, ‖v i‖ := by
    have := hbd (-(τ : ℂ)⁻¹) hw0 x
    rw [← eC_coe hw0, him] at this
    have e1 : (1 + ‖-(τ : ℂ)⁻¹‖) ^ d ≤ (1 + b) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have e2 : ‖(τ : ℂ)‖ ^ 2 / τ.im = a ^ 2 * b := by simp [a, b, div_eq_mul_inv]
    rw [e2] at this
    calc ‖x‖ ^ p * ‖evD q x v (eC (-(τ : ℂ)⁻¹))‖
        ≤ (‖x‖ ^ p * ‖iteratedFDeriv ℝ q (eC (-(τ : ℂ)⁻¹)) x‖) * ∏ i, ‖v i‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (norm_evD_le q x v _) (by positivity)
      _ ≤ C * (1 + ‖-(τ : ℂ)⁻¹‖) ^ d * (1 + a ^ 2 * b) ^ d * ∏ i, ‖v i‖ :=
          mul_le_mul_of_nonneg_right this hP
      _ ≤ C * (1 + b) ^ d * (1 + a ^ 2 * b) ^ d * ∏ i, ‖v i‖ := by gcongr
  -- comparison with the target shape
  have k1 : (1 + a ^ 2 * b) ≤ (1 + a) ^ 2 * (1 + b) := by nlinarith [mul_nonneg ha0 hb0]
  have k2 : (1 : ℝ) ≤ 1 + a := by linarith
  have k3 : (1 : ℝ) ≤ 1 + b := by linarith
  have t1 : (1 + a) ^ d * (1 + b) ^ d ≤ (1 + a) ^ (2 * d) * (1 + b) ^ (2 * d + 4) := by
    exact mul_le_mul (pow_le_pow_right₀ k2 (by omega)) (pow_le_pow_right₀ k3 (by omega))
      (by positivity) (by positivity)
  have t2 : b ^ 4 * ((1 + b) ^ d * (1 + a ^ 2 * b) ^ d) ≤
      (1 + a) ^ (2 * d) * (1 + b) ^ (2 * d + 4) := by
    have : (1 + a ^ 2 * b) ^ d ≤ ((1 + a) ^ 2 * (1 + b)) ^ d :=
      pow_le_pow_left₀ (by positivity) k1 d
    have hb4 : b ^ 4 ≤ (1 + b) ^ 4 := pow_le_pow_left₀ hb0 (by linarith) 4
    calc b ^ 4 * ((1 + b) ^ d * (1 + a ^ 2 * b) ^ d)
        ≤ (1 + b) ^ 4 * ((1 + b) ^ d * ((1 + a) ^ 2 * (1 + b)) ^ d) := by gcongr
      _ = (1 + a) ^ (2 * d) * (1 + b) ^ (2 * d + 4) := by rw [mul_pow, ← pow_mul]; ring
  rw [hsplit]
  calc ‖x‖ ^ p * ‖s.sign * evD q x v (eC τ) +
        ((τ : ℂ) ^ 4)⁻¹ * evD q x v (eC (-(τ : ℂ)⁻¹))‖
      ≤ ‖x‖ ^ p * ‖evD q x v (eC τ)‖ +
          ‖(((τ : ℂ) ^ 4)⁻¹)‖ * (‖x‖ ^ p * ‖evD q x v (eC (-(τ : ℂ)⁻¹))‖) := by
        have := norm_add_le (s.sign * evD q x v (eC τ))
          (((τ : ℂ) ^ 4)⁻¹ * evD q x v (eC (-(τ : ℂ)⁻¹)))
        rw [norm_mul, norm_mul, hsign, one_mul] at this
        nlinarith [pow_nonneg (norm_nonneg x) p,
          mul_nonneg (norm_nonneg (((τ : ℂ) ^ 4)⁻¹)) (norm_nonneg (evD q x v (eC (-(τ : ℂ)⁻¹))))]
    _ ≤ C * (1 + a) ^ d * (1 + b) ^ d * ∏ i, ‖v i‖ +
          b ^ 4 * (C * (1 + b) ^ d * (1 + a ^ 2 * b) ^ d * ∏ i, ‖v i‖) := by
        gcongr
    _ = C * (∏ i, ‖v i‖) * ((1 + a) ^ d * (1 + b) ^ d) +
          C * (∏ i, ‖v i‖) * (b ^ 4 * ((1 + b) ^ d * (1 + a ^ 2 * b) ^ d)) := by ring
    _ ≤ C * (∏ i, ‖v i‖) * ((1 + a) ^ (2 * d) * (1 + b) ^ (2 * d + 4)) +
          C * (∏ i, ‖v i‖) * ((1 + a) ^ (2 * d) * (1 + b) ^ (2 * d + 4)) := by
        gcongr
    _ = 2 * C * (∏ i, ‖v i‖) * (1 + a) ^ (2 * d) * (1 + b) ^ (2 * d + 4) := by ring

end ErrBound

section SmallHeight

open scoped Matrix

/-- **Uniform small-height bound** for the global 3-vector of `Sector.exists_global_cocycle`, from a
base bound on `{|Re| ≤ 1/2, Im > 7/10}`. The constant is uniform in `x` and `v`, with the Schwartz
weight `‖x‖ ^ p` and the factor `∏ ‖v j‖`. -/
private theorem Sector.exists_small_height_bound (s : Sector) (p q : ℕ) {M₀ : ℝ} {d₀ : ℕ}
    (hM₀ : 0 ≤ M₀)
    (hbase : ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), |τ.re| ≤ 1 / 2 → 7 / 10 < τ.im →
      ∀ i : Fin 3, ‖x‖ ^ p * ‖s.cvec q x v τ i‖ ≤ M₀ * (∏ j, ‖v j‖) * (1 + τ.im) ^ d₀) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (x : E8) (v : Fin q → E8), ∃ U : ℍ → Fin 3 → ℂ,
      (∀ τ : ℍ, 7 / 10 < τ.im → U τ = s.cvec q x v τ) ∧
      (∀ i : Fin 3, DifferentiableOn ℂ (fun w : ℂ => U (ofComplex w) i) upperHalfPlaneSet) ∧
      (∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) =
        matT s.sign *ᵥ U τ + cocycleTVec 4 s.sign (s.cErr q x v) τ) ∧
      ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → τ.im ≤ 3 → ∀ i : Fin 3,
        ‖x‖ ^ p * ‖U τ i‖ ≤ C * (∏ j, ‖v j‖) * τ.im⁻¹ ^ N := by
  obtain ⟨ME, dE, hME, hErr⟩ := s.exists_cErr_bound p q
  set K := cocyclePolyConst 4 d₀ (2 * dE + 4)
  have hK : 0 < K := cocyclePolyConst_pos _ _ _
  refine ⟨K * (M₀ + ME), 2 * 4 + d₀ + 5 * (2 * dE + 4) + 10, by positivity, fun x v => ?_⟩
  obtain ⟨U, hU, hUd, hUS, hUT⟩ := s.exists_global_cocycle q x v
  refine ⟨U, hU, hUd, hUT, fun τ hre him i => ?_⟩
  set P := ∏ j, ‖v j‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => norm_nonneg _
  rcases (pow_nonneg (norm_nonneg x) p).eq_or_lt with hc | hc
  · rw [← hc, zero_mul]; positivity
  set c := ‖x‖ ^ p
  have hE : ∀ τ : ℍ, ‖s.cErr q x v τ‖ ≤
      ME * P / c * (1 + ‖(τ : ℂ)‖) ^ (2 * dE + 4) * (1 + τ.im⁻¹) ^ (2 * dE + 4) := by
    intro τ
    have h := hErr x v τ
    have h1 : (1 + ‖(τ : ℂ)‖) ^ (2 * dE) ≤ (1 + ‖(τ : ℂ)‖) ^ (2 * dE + 4) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (τ : ℂ)]) (by omega)
    have h2 : c * ‖s.cErr q x v τ‖ ≤
        ME * P * (1 + ‖(τ : ℂ)‖) ^ (2 * dE + 4) * (1 + τ.im⁻¹) ^ (2 * dE + 4) :=
      h.trans (by gcongr)
    rw [show ME * P / c * (1 + ‖(τ : ℂ)‖) ^ (2 * dE + 4) * (1 + τ.im⁻¹) ^ (2 * dE + 4) =
      (ME * P * (1 + ‖(τ : ℂ)‖) ^ (2 * dE + 4) * (1 + τ.im⁻¹) ^ (2 * dE + 4)) / c by ring]
    rw [le_div_iff₀ hc, mul_comm]; exact h2
  have hB : ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → (7 / 10 : ℝ) < τ.im →
      ∀ i : Fin 3, ‖U τ i‖ ≤ M₀ * P / c * (1 + τ.im) ^ d₀ := by
    intro τ h1 h2 i
    rw [hU τ h2, show M₀ * P / c * (1 + τ.im) ^ d₀ = M₀ * P * (1 + τ.im) ^ d₀ / c by ring,
      le_div_iff₀ hc, mul_comm]
    exact hbase x v τ h1 h2 i
  have h := global_cocycle_poly_bound_const (k := 4) (s.sign_cases) (by positivity)
    (by positivity) hE hUS hUT hB τ hre him i
  calc c * ‖U τ i‖
      ≤ c * (K * (M₀ * P / c + ME * P / c) *
          τ.im⁻¹ ^ (2 * 4 + d₀ + 5 * (2 * dE + 4) + 10)) := by gcongr
    _ = K * (M₀ + ME) * P * τ.im⁻¹ ^ (2 * 4 + d₀ + 5 * (2 * dE + 4) + 10) := by
        field_simp

end SmallHeight

/-! ### Section 5K: the base bound for `F` at large height

The ray and line bounds of the `A`- and `B`-kernels used to build `hiP` are uniform in `τ` on all of
`{Im τ ≥ 11/10}` (Section 4B), so the Schwartz seminorms of `hiP` are bounded uniformly there. Hence
`F_s = hiP A + πiτ hiP B` grows at most linearly in `τ`. -/

section HiBaseBound

/-- The Schwartz seminorms of the `hi` operator of the `A`/`B` part are bounded uniformly on
`{Im τ ≥ 11/10}`. -/
private lemma Sector.exists_hiP_seminorm_bound (s : Sector) {p : Part} (hp : p ≠ .F) (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ τ : ℂ, 11 / 10 ≤ τ.im → SchwartzMap.seminorm ℝ k q (s.hiP p τ) ≤ M := by
  obtain ⟨C₁, hC₁, h₁⟩ := s.exists_bound_hi_on_ray_AB hp
  obtain ⟨C₂, hC₂, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have key : ∀ τ : ℂ, 11 / 10 ≤ τ.im → SchwartzMap.seminorm ℝ k q (s.hiP p τ) ≤
      (2 * schwartzGaussianConst 8 k q π *
          (∫ u in Set.Ioi (1 : ℝ)⁻¹,
            ((1 : ℝ)⁻¹)⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * (1 + π * (1 + ((1 : ℝ)⁻¹)⁻¹)) ^ q) +
        schwartzGaussianConst 8 k q (π * 1) *
          Real.exp (π * 1) * (1 + π * (1 + 1)) ^ q +
        schwartzGaussianConst 8 k q (π * 1) *
          (∫ t in Set.Ioi (1 : ℝ), Real.exp (-(π / 2) * t) * (1 + π * t) ^ q)) *
        max C₁ C₂ := by
    intro τ him
    have him' : 11 / 10 ≤ (ofComplex τ).im := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by linarith)]; exact him
    have hmin : min (1 : ℝ)⁻¹ 1 = 1 := by norm_num
    have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ (ofComplex τ).im :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    obtain ⟨f, hf, -, hsem⟩ := exists_schwartzMap_Trect s (Y := 1) (C := max C₁ C₂) one_pos
      (le_max_of_le_left hC₁.le) (φ := s.kerP p (ofComplex τ)) (g3 := s.g3P p (ofComplex τ))
      (by rw [hmin]; exact s.aestronglyMeasurable_kerP_ray p him')
      (by
        rw [hmin]
        filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hu1
        have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
        rw [ofComplex_I_mul hu0]
        refine (h₁ _ him' u hu0 hu1
          (imPt_orbit_disjoint_of_ne (by linarith) hu0 hu1 hu)).trans ?_
        gcongr; exact le_max_left _ _)
      (s.aestronglyMeasurable_g3P_line_one p him')
      (fun x hx => (h₂ _ him' x hx.1 hx.2).trans (le_max_right _ _))
    have hfeq : s.hiP p τ = f := by
      ext x; rw [s.hiP_apply hp him, hf]
    rw [hfeq]; exact hsem k q
  refine ⟨_, ?_, key⟩
  exact (apply_nonneg _ _).trans (key (2 * I) (by simp; norm_num))

/-- Linear growth of the seminorms of `hiF = F_s` on `{Im τ ≥ 11/10}`. -/
private lemma Sector.exists_hiF_seminorm_bound (s : Sector) (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, 11 / 10 ≤ τ.im →
      SchwartzMap.seminorm ℝ k q (s.hiF τ) ≤ M * (1 + ‖τ‖) := by
  obtain ⟨MA, hMA, hA⟩ := s.exists_hiP_seminorm_bound (p := .A) (by decide) k q
  obtain ⟨MB, hMB, hB⟩ := s.exists_hiP_seminorm_bound (p := .B) (by decide) k q
  refine ⟨MA + π * MB, by positivity, fun τ him => ?_⟩
  have hnorm : ‖(π : ℂ) * I * τ‖ = π * ‖τ‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hτ0 : 0 ≤ ‖τ‖ := norm_nonneg _
  calc SchwartzMap.seminorm ℝ k q (s.hiF τ)
      ≤ SchwartzMap.seminorm ℝ k q (s.hiP .A τ) +
          SchwartzMap.seminorm ℝ k q (((π : ℂ) * I * τ) • s.hiP .B τ) :=
        map_add_le_add _ _ _
    _ = SchwartzMap.seminorm ℝ k q (s.hiP .A τ) +
          π * ‖τ‖ * SchwartzMap.seminorm ℝ k q (s.hiP .B τ) := by
        rw [seminorm_smul_complex, hnorm]
    _ ≤ MA + π * ‖τ‖ * MB := by gcongr; exacts [hA τ him, hB τ him]
    _ ≤ (MA + π * MB) * (1 + ‖τ‖) := by nlinarith [Real.pi_pos, mul_nonneg hτ0 hMA]

/-- Pointwise form of a seminorm bound, scalarized at `D^q(·)(x)(v)`. -/
private lemma pow_mul_norm_evD_le_seminorm (p q : ℕ) (x : E8) (v : Fin q → E8)
    (f : 𝓢(E8, ℂ)) :
    ‖x‖ ^ p * ‖evD q x v f‖ ≤ SchwartzMap.seminorm ℝ p q f * ∏ j, ‖v j‖ := by
  calc ‖x‖ ^ p * ‖evD q x v f‖
      ≤ ‖x‖ ^ p * (‖iteratedFDeriv ℝ q f x‖ * ∏ j, ‖v j‖) :=
        mul_le_mul_of_nonneg_left (norm_evD_le q x v f) (by positivity)
    _ = (‖x‖ ^ p * ‖iteratedFDeriv ℝ q f x‖) * ∏ j, ‖v j‖ := by ring
    _ ≤ SchwartzMap.seminorm ℝ p q f * ∏ j, ‖v j‖ :=
        mul_le_mul_of_nonneg_right (SchwartzMap.le_seminorm ℝ p q f x)
          (Finset.prod_nonneg fun j _ => norm_nonneg _)

/-- **Base bound for the `F`-components at large height**: on `{|Re τ| ≤ 1/2, Im τ > 11/10}` the
first two components `F(τ)`, `F(τ + 1)` of the cocycle 3-vector grow at most linearly in `Im τ`,
uniformly in `x` and `v` (with the Schwartz weight `‖x‖ ^ p`). -/
private theorem Sector.exists_cvec_F_hi_bound (s : Sector) (p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), |τ.re| ≤ 1 / 2 → 11 / 10 < τ.im →
      ‖x‖ ^ p * ‖s.cvec q x v τ 0‖ ≤ M * (∏ j, ‖v j‖) * (1 + τ.im) ∧
      ‖x‖ ^ p * ‖s.cvec q x v τ 1‖ ≤ M * (∏ j, ‖v j‖) * (1 + τ.im) := by
  obtain ⟨M, hM, hF⟩ := s.exists_hiF_seminorm_bound p q
  refine ⟨2 * M, by positivity, fun x v τ hre him => ?_⟩
  set P := ∏ j, ‖v j‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hτn : ‖(τ : ℂ)‖ ≤ 1 / 2 + τ.im := by
    have h := Complex.norm_le_abs_re_add_abs_im (τ : ℂ)
    rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos τ.im_pos] at h
    linarith
  have hτn1 : ‖(τ : ℂ) + 1‖ ≤ 3 / 2 + τ.im := (norm_add_le _ _).trans (by simp; linarith)
  -- the bound at any point `w` with `Im w > 11/10`
  have hw : ∀ w : ℂ, 11 / 10 < w.im → ‖w‖ ≤ 3 / 2 + τ.im →
      ‖x‖ ^ p * ‖evD q x v (s.globF w)‖ ≤ 2 * M * P * (1 + τ.im) := by
    intro w hwim hwn
    rw [s.globF_eq_hiF hwim]
    calc ‖x‖ ^ p * ‖evD q x v (s.hiF w)‖
        ≤ SchwartzMap.seminorm ℝ p q (s.hiF w) * P := pow_mul_norm_evD_le_seminorm p q x v _
      _ ≤ M * (1 + ‖w‖) * P := by gcongr; exact hF w hwim.le
      _ ≤ M * (2 * (1 + τ.im)) * P := by gcongr; linarith [τ.im_pos]
      _ = 2 * M * P * (1 + τ.im) := by ring
  refine ⟨?_, ?_⟩
  · simp only [Sector.cvec, Matrix.cons_val_zero]
    exact hw τ him (by linarith)
  · simp only [Sector.cvec, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hw ((τ : ℂ) + 1) (by simpa using him) hτn1

/-! #### The band `7/10 < Im τ ≤ 11/10` -/

/-- Uniform seminorm bound for the near-axis `lo` family (it is `0` off its box). -/
private lemma Sector.exists_loNearP_seminorm_bound (s : Sector) (p : Part) (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, SchwartzMap.seminorm ℝ k q (s.loNearP p τ) ≤ M := by
  obtain ⟨C, -, h⟩ := s.lo_near_data p
  have hM : 0 ≤ trectDetourVertK (3 / 2) (3 / 2) k q * C := by
    obtain ⟨f, -, -, hsem⟩ := h (τ := I) (by norm_num) (by simp; norm_num) (by simp; norm_num)
    exact (apply_nonneg _ _).trans (hsem k q)
  refine ⟨_, hM, fun τ => ?_⟩
  unfold Sector.loNearP
  split_ifs with hτ
  · obtain ⟨f, hf, -, hsem⟩ := h hτ.1 hτ.2.1 hτ.2.2
    have hfeq : (s.exists_schwartz_lo_near p hτ.1 hτ.2.1 hτ.2.2).choose = f := by
      ext x; rw [(s.exists_schwartz_lo_near p hτ.1 hτ.2.1 hτ.2.2).choose_spec.1 x, hf x]
    rw [hfeq]; exact hsem k q
  · simpa using hM

/-- Uniform seminorm bound for the off-axis `lo` family (it is `0` off its box). -/
private lemma Sector.exists_loOffP_seminorm_bound (s : Sector) (p : Part) (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, SchwartzMap.seminorm ℝ k q (s.loOffP p τ) ≤ M := by
  obtain ⟨C, -, h⟩ := s.lo_off_data p
  have hM : 0 ≤ trectK (3 / 2) k q * C := by
    obtain ⟨f, -, -, hsem⟩ := h (τ := 1 / 2 + I) (by norm_num) (by norm_num) (by simp; norm_num)
      (by simp; norm_num)
    exact (apply_nonneg _ _).trans (hsem k q)
  refine ⟨_, hM, fun τ => ?_⟩
  unfold Sector.loOffP
  split_ifs with hτ
  · obtain ⟨f, hf, -, hsem⟩ := h hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2
    have hfeq : (s.exists_schwartz_lo_off p hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2).choose = f := by
      ext x
      rw [(s.exists_schwartz_lo_off p hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2).choose_spec.1 x, hf x]
    rw [hfeq]; exact hsem k q
  · simpa using hM

/-- Seminorms of the complex Gaussian `e(v)` on a bounded region above `Im v = 7/10`. -/
private lemma exists_gaussC_seminorm_bound (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℂ, 7 / 10 ≤ v.im → ‖v‖ ≤ 4 →
      SchwartzMap.seminorm ℝ k q (gaussianComplexSchwartz (ofComplex v)) ≤ M := by
  obtain ⟨C, d, hC, h⟩ := exists_gaussianComplex_poly_bound k q
  refine ⟨C * 5 ^ d * 3 ^ d, by positivity, fun v hv hvn => ?_⟩
  have hv0 : 0 < v.im := by linarith
  refine SchwartzMap.seminorm_le_bound ℝ k q _ (by positivity) fun x => ?_
  have hx := h v hv0 x
  have hfun : (gaussianComplexSchwartz (ofComplex v) : E8 → ℂ) =
      fun y => cexp (π * I * v * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y; rw [gaussianComplexSchwartz_apply, coe_ofComplex hv0]
  rw [hfun]
  refine hx.trans ?_
  have h1 : (1 + ‖v‖) ^ d ≤ 5 ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
  have h2 : (1 + v.im⁻¹) ^ d ≤ 3 ^ d := by
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : v.im⁻¹ ≤ 10 / 7 := by
      rw [inv_le_comm₀ hv0 (by norm_num)]; linarith
    linarith
  calc C * (1 + ‖v‖) ^ d * (1 + v.im⁻¹) ^ d ≤ C * 5 ^ d * 3 ^ d := by gcongr

/-- Seminorms of the Gaussian correction `corrB`. -/
private lemma exists_corrB_seminorm_bound (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : ℂ, 7 / 10 ≤ v.im → ‖v‖ ≤ 3 →
      SchwartzMap.seminorm ℝ k q (corrB v) ≤ M := by
  obtain ⟨G, hG, hg⟩ := exists_gaussC_seminorm_bound k q
  refine ⟨π⁻¹ * (G + G), by positivity, fun v hv hvn => ?_⟩
  have hv1 : ‖v + 1‖ ≤ 4 := (norm_add_le _ _).trans (by simp; linarith)
  have hn : ‖((π : ℂ) * I)⁻¹‖ = π⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  unfold corrB
  rw [seminorm_smul_complex, hn]
  gcongr
  refine (map_sub_le_add _ _ _).trans (add_le_add (hg _ (by simpa using hv) hv1) (hg v hv ?_))
  linarith

/-- Seminorms of the global `B` family on the band `7/10 < Im ≤ 11/10` (any `Re`). -/
private lemma Sector.exists_globB_band_seminorm_bound (s : Sector) (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 7 / 10 < w.im → w.im ≤ 11 / 10 →
      SchwartzMap.seminorm ℝ k q (s.globB w) ≤ M := by
  obtain ⟨M₁, hM₁, h₁⟩ := s.exists_loOffP_seminorm_bound .B k q
  obtain ⟨M₂, hM₂, h₂⟩ := s.exists_loNearP_seminorm_bound .B k q
  obtain ⟨M₃, hM₃, h₃⟩ := exists_corrB_seminorm_bound k q
  refine ⟨M₁ + M₂ + M₃, by positivity, fun w hw1 hw2 => ?_⟩
  have hn : ¬ (11 / 10 < w.im) := not_lt.mpr hw2
  unfold Sector.globB; simp only [hn, ↓reduceIte]
  set u := w - (reShift w : ℂ) with hu
  obtain ⟨hr1, hr2⟩ := reShift_bounds w
  rw [← hu] at hr1 hr2
  have huim : u.im = w.im := by simp [hu]
  have hun : ‖u‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    have e1 : |u.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have e2 : |u.im| ≤ 11 / 10 := by rw [huim, abs_of_pos (by linarith)]; exact hw2
    linarith
  have hun1 : ‖u - 1‖ ≤ 3 := (norm_sub_le _ _).trans (by simp; linarith)
  have hc0 := h₃ u (by rw [huim]; linarith) (by linarith)
  have hc1 := h₃ (u - 1) (by simp; linarith) hun1
  unfold Sector.bandB
  split_ifs
  · unfold Sector.bandB1
    refine (map_add_le_add _ _ _).trans ?_
    linarith [h₁ u]
  · unfold Sector.bandB2
    refine (map_add_le_add _ _ _).trans ?_
    linarith [h₂ u]
  · unfold Sector.bandB3
    refine (map_add_le_add _ _ _).trans ?_
    linarith [h₁ u]

/-- Seminorms of `F_s = globF` on the band `7/10 < Im ≤ 11/10`, `|Re| ≤ 3/2`. -/
private lemma Sector.exists_globF_band_seminorm_bound (s : Sector) (k q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 7 / 10 < w.im → w.im ≤ 11 / 10 → |w.re| ≤ 3 / 2 →
      SchwartzMap.seminorm ℝ k q (s.globF w) ≤ M := by
  obtain ⟨M₁, hM₁, h₁⟩ := s.exists_loOffP_seminorm_bound .F k q
  obtain ⟨M₂, hM₂, h₂⟩ := s.exists_loNearP_seminorm_bound .F k q
  obtain ⟨G, hG, hg⟩ := exists_gaussC_seminorm_bound k q
  obtain ⟨MB, hMB, hB⟩ := s.exists_globB_band_seminorm_bound k q
  refine ⟨M₁ + M₂ + G + 2 * π * MB, by positivity, fun w hw1 hw2 hwre => ?_⟩
  obtain ⟨hr1, hr2⟩ := reShift_bounds w
  have hre' : |(w - (reShift w : ℂ)).re| < 3 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [s.globF_eq_loFG_sub hw1 (by linarith) (reShift w) hre']
  set m := reShift w
  set u := w - (m : ℂ) with hu
  have hmre : |(m : ℝ)| ≤ 2 := by
    have e : u.re = w.re - m := by simp [hu]
    rw [e] at hr1 hr2
    obtain ⟨h1, h2⟩ := abs_le.mp hwre
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have huim : u.im = w.im := by simp [hu]
  have hun : ‖u‖ ≤ 4 := by
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    have e1 : |u.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have e2 : |u.im| ≤ 11 / 10 := by rw [huim, abs_of_pos (by linarith)]; exact hw2
    linarith
  have hloF : SchwartzMap.seminorm ℝ k q (s.loF u) ≤ M₁ + M₂ := by
    unfold Sector.loF
    split_ifs
    · linarith [h₂ u]
    · linarith [h₁ u]
  have hnm : ‖(π : ℂ) * I * (m : ℂ)‖ ≤ 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    nlinarith [Real.pi_pos, hmre]
  calc SchwartzMap.seminorm ℝ k q (s.loFG u + ((π : ℂ) * I * (m : ℂ)) • s.globB w)
      ≤ SchwartzMap.seminorm ℝ k q (s.loFG u) +
          ‖(π : ℂ) * I * (m : ℂ)‖ * SchwartzMap.seminorm ℝ k q (s.globB w) := by
        rw [← seminorm_smul_complex]; exact map_add_le_add _ _ _
    _ ≤ (M₁ + M₂ + G) + 2 * π * MB := by
        gcongr
        · unfold Sector.loFG
          exact (map_add_le_add _ _ _).trans
            (add_le_add hloF (hg u (by rw [huim]; linarith) hun))
        · exact hB w hw1 hw2
    _ = M₁ + M₂ + G + 2 * π * MB := by ring

/-- **Base bound for the `F`-components** on all of `{|Re τ| ≤ 1/2, Im τ > 7/10}`: the first two
components `F(τ)`, `F(τ + 1)` of the cocycle 3-vector grow at most linearly in `Im τ`, uniformly in
`x` and `v`. Only the `U₂` component of `hbase` is left. -/
private theorem Sector.exists_cvec_F_base_bound (s : Sector) (p q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), |τ.re| ≤ 1 / 2 → 7 / 10 < τ.im →
      ‖x‖ ^ p * ‖s.cvec q x v τ 0‖ ≤ M * (∏ j, ‖v j‖) * (1 + τ.im) ∧
      ‖x‖ ^ p * ‖s.cvec q x v τ 1‖ ≤ M * (∏ j, ‖v j‖) * (1 + τ.im) := by
  obtain ⟨M₁, hM₁, h₁⟩ := s.exists_cvec_F_hi_bound p q
  obtain ⟨M₂, hM₂, h₂⟩ := s.exists_globF_band_seminorm_bound p q
  refine ⟨M₁ + M₂, by positivity, fun x v τ hre him => ?_⟩
  set P := ∏ j, ‖v j‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => norm_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + τ.im := by linarith
  by_cases hhi : 11 / 10 < τ.im
  · obtain ⟨a, b⟩ := h₁ x v τ hre hhi
    have hle : M₁ * P * (1 + τ.im) ≤ (M₁ + M₂) * P * (1 + τ.im) := by gcongr; linarith
    exact ⟨a.trans hle, b.trans hle⟩
  · push Not at hhi
    have hband : ∀ w : ℂ, w.im = τ.im → |w.re| ≤ 3 / 2 →
        ‖x‖ ^ p * ‖evD q x v (s.globF w)‖ ≤ (M₁ + M₂) * P * (1 + τ.im) := by
      intro w hw hwre
      calc ‖x‖ ^ p * ‖evD q x v (s.globF w)‖
          ≤ SchwartzMap.seminorm ℝ p q (s.globF w) * P := pow_mul_norm_evD_le_seminorm p q x v _
        _ ≤ M₂ * P := by gcongr; exact h₂ w (by rw [hw]; exact him) (by rw [hw]; exact hhi) hwre
        _ ≤ (M₁ + M₂) * P * (1 + τ.im) := by
            have : M₂ * P ≤ (M₁ + M₂) * P := by gcongr; linarith
            have h0 : (0 : ℝ) ≤ (M₁ + M₂) * P := by positivity
            nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ τ.im)]
    refine ⟨?_, ?_⟩
    · simp only [Sector.cvec, Matrix.cons_val_zero]
      exact hband τ rfl (by simpa using hre.trans (by norm_num))
    · simp only [Sector.cvec, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine hband ((τ : ℂ) + 1) (by simp) ?_
      simp only [Complex.add_re, UpperHalfPlane.coe_re, Complex.one_re]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩

end HiBaseBound

/-! ### Section 5L: height-uniform contour bounds for `U₂` -/

section U2BaseBound

/-- Split version of `exists_schwartzMap_vertPiece`: the kernel is bounded by `C` on `(Y₀, T]` and
by `Ct e^{-πu}` above `T`. -/
private lemma exists_schwartzMap_vertPiece_split {Y₀ T C Ct : ℝ} (hY₀ : 0 < Y₀) (hT : Y₀ ≤ T)
    (hC : 0 ≤ C) (hCt : 0 ≤ Ct) (c : ℝ) {φ : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Y₀)))
    (hφ_bd : ∀ u ∈ Set.Ioc Y₀ T, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C)
    (hφ_tail : ∀ u ∈ Set.Ioi T, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ u in Set.Ioi Y₀,
        ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * T⁻¹) * (T - Y₀) * (Y₀⁻¹ ^ 4 * C) *
          Real.exp (π * T⁻¹) * (1 + π * (|c| + Y₀⁻¹)) ^ q + vertDetourTailK T c p q * Ct) := by
  have hT0 : 0 < T := hY₀.trans_le hT
  have hγim : ∀ u : ℝ, 0 < u → ((c : ℂ) + I / (u : ℂ)).im = u⁻¹ := by
    intro u hu
    simp only [Complex.add_im, Complex.ofReal_im, zero_add]
    rw [div_eq_mul_inv, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      ← Complex.ofReal_inv, Complex.ofReal_re]
  have hγn : ∀ u : ℝ, Y₀ ≤ u → ‖(c : ℂ) + I / (u : ℂ)‖ ≤ |c| + Y₀⁻¹ := by
    intro u hu
    have hu0 : 0 < u := hY₀.trans_le hu
    calc ‖(c : ℂ) + I / (u : ℂ)‖ ≤ ‖(c : ℂ)‖ + ‖I / (u : ℂ)‖ := norm_add_le _ _
      _ = |c| + u⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg hu0.le, one_div]
      _ ≤ |c| + Y₀⁻¹ := by gcongr
  have hmeas_Ioc := hφ_meas.mono_set (fun u (hu : u ∈ Set.Ioc Y₀ T) => (hu.1 : u ∈ Set.Ioi Y₀))
  obtain ⟨f₁, hf₁, hr₁, -, hs₁⟩ := exists_schwartzMap_seg (a := Y₀) (b := T) (lam := T⁻¹)
    (Mγ := |c| + Y₀⁻¹) (C := Y₀⁻¹ ^ 4 * C) hT (inv_pos.mpr hT0) (by positivity)
    (w := fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))))
    (γ := fun u : ℝ => (c : ℂ) + I / (u : ℂ))
    ((by fun_prop : Measurable fun u : ℝ => ((u : ℂ) ^ 4)⁻¹).aestronglyMeasurable.mul hmeas_Ioc)
    (fun u hu => by
      have hu0 : 0 < u := hY₀.trans hu.1
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
      have hinv4 : (u ^ 4)⁻¹ ≤ Y₀⁻¹ ^ 4 := by
        rw [inv_pow]; exact inv_anti₀ (pow_pos hY₀ 4) (pow_le_pow_left₀ hY₀.le hu.1.le 4)
      exact mul_le_mul hinv4 (hφ_bd u hu) (norm_nonneg _) (by positivity))
    ((by fun_prop : Measurable fun u : ℝ => (c : ℂ) + I / (u : ℂ)).aestronglyMeasurable)
    (fun u hu => by
      rw [hγim u (hY₀.trans hu.1)]; exact inv_anti₀ (hY₀.trans hu.1) hu.2)
    (fun u hu => hγn u hu.1.le)
  obtain ⟨f₂, hf₂, hr₂, -, hs₂⟩ := exists_schwartzMap_vertPiece hT0 hCt c
    (hφ_meas.mono_set (Set.Ioi_subset_Ioi hT))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hφ_tail u hu)
  refine ⟨f₁ + f₂, fun x => ?_, fun x y hxy => ?_, fun p q => ?_⟩
  · -- integrability on `(Y₀, ∞)` from a global exponential bound
    have hglob : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y₀)),
        ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ (C * Real.exp (π * T) + Ct) * Real.exp (-π * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he : 0 ≤ Real.exp (-π * u) := (Real.exp_pos _).le
      rcases le_or_gt u T with h | h
      · have h1 : 1 ≤ Real.exp (π * T) * Real.exp (-π * u) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
        calc ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C := hφ_bd u ⟨hu, h⟩
          _ ≤ C * (Real.exp (π * T) * Real.exp (-π * u)) := le_mul_of_one_le_right hC h1
          _ ≤ (C * Real.exp (π * T) + Ct) * Real.exp (-π * u) := by nlinarith
      · calc ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u) := hφ_tail u h
          _ ≤ (C * Real.exp (π * T) + Ct) * Real.exp (-π * u) := by
            gcongr; linarith [mul_nonneg hC (Real.exp_pos (π * T)).le]
    have hint := (integrableOn_vert_integrand hY₀ (sq_nonneg ‖x‖) hφ_meas hglob).const_mul
      (cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)))
    have hfun : (fun u : ℝ => ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =ᵐ[volume.restrict
          (Set.Ioi Y₀)] fun u : ℝ => cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          (((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hY₀.trans hu).ne'
      have he : cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        field_simp [hu0]; ring_nf; rw [Complex.I_sq]; ring
      rw [he]; ring
    have hint' : IntegrableOn _ (Set.Ioi Y₀) volume := Integrable.congr hint hfun.symm
    rw [add_apply, hf₁, hf₂, intervalIntegral.integral_of_le hT,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint'.mono_set fun u (hu : u ∈ Set.Ioc Y₀ T) => (hu.1 : u ∈ Set.Ioi Y₀))
          (hint'.mono_set (Set.Ioi_subset_Ioi hT)),
      Set.Ioc_union_Ioi_eq_Ioi hT]
  · simp only [add_apply, hr₁ x y hxy, hr₂ x y hxy]
  · refine (map_add_le_add _ _ _).trans (add_le_add (hs₁ p q) ?_)
    refine (hs₂ p q).trans (le_of_eq ?_)
    simp only [vertDetourTailK]; ring

/-- Split version of `exists_schwartzMap_upPiece`: the kernel is bounded by `C` on `(Y, T]` and by
`Ct e^{-πt}` above `T`. -/
private lemma exists_schwartzMap_upPiece_split {Y T C Ct : ℝ} (hY : 0 < Y) (hT : Y ≤ T)
    (hC : 0 ≤ C) (hCt : 0 ≤ Ct) {φ : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun t : ℝ => φ (ofComplex (I * (t : ℂ))))
      (volume.restrict (Set.Ioi Y)))
    (hφ_bd : ∀ t ∈ Set.Ioc Y T, ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ C)
    (hφ_tail : ∀ t ∈ Set.Ioi T, ‖φ (ofComplex (I * (t : ℂ)))‖ ≤ Ct * Real.exp (-π * t)) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = ∫ t in Set.Ioi Y,
        φ (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        schwartzGaussianConst 8 p q (π * Y) * (T - Y) * C * Real.exp (π * Y) *
          (1 + π * T) ^ q + upDetourTailK T p q * Ct) := by
  have hT0 : 0 < T := hY.trans_le hT
  have hmeas_Ioc := hφ_meas.mono_set (fun u (hu : u ∈ Set.Ioc Y T) => (hu.1 : u ∈ Set.Ioi Y))
  obtain ⟨f₁, hf₁, hr₁, -, hs₁⟩ := exists_schwartzMap_seg (a := Y) (b := T) (lam := Y)
    (Mγ := T) (C := C) hT hY hC
    (w := fun t : ℝ => φ (ofComplex (I * (t : ℂ)))) (γ := fun t : ℝ => I * (t : ℂ))
    hmeas_Ioc hφ_bd
    ((by fun_prop : Measurable fun t : ℝ => I * (t : ℂ)).aestronglyMeasurable)
    (fun t ht => by simpa using ht.1.le)
    (fun t ht => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hY.trans ht.1).le]
      exact ht.2)
  obtain ⟨f₂, hf₂, hr₂, -, hs₂⟩ := exists_schwartzMap_upPiece hT0 hCt
    (hφ_meas.mono_set (Set.Ioi_subset_Ioi hT))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hφ_tail u hu)
  refine ⟨f₁ + f₂, fun x => ?_, fun x y hxy => ?_, fun p q => ?_⟩
  · have hglob : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Y)),
        ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ (C * Real.exp (π * T) + Ct) * Real.exp (-π * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he : 0 ≤ Real.exp (-π * u) := (Real.exp_pos _).le
      rcases le_or_gt u T with h | h
      · have h1 : 1 ≤ Real.exp (π * T) * Real.exp (-π * u) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
        calc ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C := hφ_bd u ⟨hu, h⟩
          _ ≤ C * (Real.exp (π * T) * Real.exp (-π * u)) := le_mul_of_one_le_right hC h1
          _ ≤ (C * Real.exp (π * T) + Ct) * Real.exp (-π * u) := by nlinarith
      · calc ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u) := hφ_tail u h
          _ ≤ (C * Real.exp (π * T) + Ct) * Real.exp (-π * u) := by
            gcongr; linarith [mul_nonneg hC (Real.exp_pos (π * T)).le]
    have hint := integrableOn_up_integrand (sq_nonneg ‖x‖) hφ_meas hglob hY
    have hseg : (∫ t in Y..T, φ (ofComplex (I * (t : ℂ))) *
          cexp (π * I * (I * (t : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
        ∫ t in Set.Ioc Y T, φ (ofComplex (I * (t : ℂ))) *
          cexp (-π * (t : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by
      rw [intervalIntegral.integral_of_le hT]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      congr 2
      ring_nf; rw [Complex.I_sq]; ring
    rw [add_apply, hf₁, hf₂, hseg,
      ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set fun u (hu : u ∈ Set.Ioc Y T) => (hu.1 : u ∈ Set.Ioi Y))
        (hint.mono_set (Set.Ioi_subset_Ioi hT)),
      Set.Ioc_union_Ioi_eq_Ioi hT]
  · simp only [add_apply, hr₁ x y hxy, hr₂ x y hxy]
  · refine (map_add_le_add _ _ _).trans (add_le_add (hs₁ p q) ?_)
    refine (hs₂ p q).trans ?_
    have hI : 0 ≤ ∫ t in Set.Ioi T, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q :=
      setIntegral_nonneg measurableSet_Ioi fun t ht => by
        have ht0 : 0 ≤ t := (hT0.trans ht).le; positivity
    have hK := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos hT0)
    simp only [upDetourTailK]
    nlinarith [mul_nonneg (mul_nonneg hK.le hCt) hI]


/-- Segment part of the seminorm constant of `exists_schwartzMap_TrectSplit`. -/
private def trectSplitSegK (Y T : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  2 * (schwartzGaussianConst 8 p q (π * T⁻¹) * (T - Y⁻¹) * Y ^ 4 * Real.exp (π * T⁻¹) *
      (1 + π * (1 + Y)) ^ q) +
    schwartzGaussianConst 8 p q (π * Y) * Real.exp (π * Y) * (1 + π * (1 + Y)) ^ q +
    schwartzGaussianConst 8 p q (π * Y) * (T - Y) * Real.exp (π * Y) * (1 + π * T) ^ q

/-- Ray part of the seminorm constant of `exists_schwartzMap_TrectSplit`. -/
private def trectSplitTailK (T : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  2 * vertDetourTailK T 1 p q + upDetourTailK T p q

/-- Split version of `exists_schwartzMap_Trect`: the kernel is bounded by `C` on the rays up to
height `T` and by `Ct e^{-πu}` above `T`; the seminorm bound separates the two constants. -/
private lemma exists_schwartzMap_TrectSplit (s : Sector) {Y T C Ct : ℝ} (hY : 0 < Y) (hTi : Y⁻¹ ≤ T)
    (hTY : Y ≤ T) (hC : 0 ≤ C) (hCt : 0 ≤ Ct) {φ g3 : ℍ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi (min Y⁻¹ Y))))
    (hφ_bd : ∀ u ∈ Set.Ioc (min Y⁻¹ Y) T, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C)
    (hφ_tail : ∀ u ∈ Set.Ioi T, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + (Y : ℂ) * I))‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ),
      (∀ x, f x = TrectVal s Y φ g3 (‖x‖ ^ 2)) ∧
      Radial f ∧
      (∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        trectSplitSegK Y T p q * C + trectSplitTailK T p q * Ct) := by
  have hsub_inv : Set.Ioi Y⁻¹ ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_left _ _)
  have hsub_Y : Set.Ioi Y ⊆ Set.Ioi (min Y⁻¹ Y) := Set.Ioi_subset_Ioi (min_le_right _ _)
  have hφ_meas_inv := hφ_meas.mono_set hsub_inv
  have hφ_bd_inv : ∀ u ∈ Set.Ioc Y⁻¹ T, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C :=
    fun u hu => hφ_bd u ⟨lt_of_le_of_lt (min_le_left _ _) hu.1, hu.2⟩
  have hφ_meas_Y := hφ_meas.mono_set hsub_Y
  have hφ_bd_Y : ∀ u ∈ Set.Ioc Y T, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ C :=
    fun u hu => hφ_bd u ⟨lt_of_le_of_lt (min_le_right _ _) hu.1, hu.2⟩
  obtain ⟨fvM, hfvM_eq, hfvM_rad, hfvM_sem⟩ :=
    exists_schwartzMap_vertPiece_split (inv_pos.mpr hY) hTi hC hCt (-1) hφ_meas_inv hφ_bd_inv
      hφ_tail
  obtain ⟨fvP, hfvP_eq, hfvP_rad, hfvP_sem⟩ :=
    exists_schwartzMap_vertPiece_split (inv_pos.mpr hY) hTi hC hCt 1 hφ_meas_inv hφ_bd_inv
      hφ_tail
  obtain ⟨fv0, hfv0_eq, hfv0_rad, hfv0_sem⟩ :=
    exists_schwartzMap_vertPiece_split (inv_pos.mpr hY) hTi hC hCt 0 hφ_meas_inv hφ_bd_inv
      hφ_tail
  obtain ⟨fup, hfup_eq, hfup_rad, hfup_sem⟩ :=
    exists_schwartzMap_upPiece_split hY hTY hC hCt hφ_meas_Y hφ_bd_Y hφ_tail
  have hmap_shift : ∀ (a b c : ℝ),
      Measure.map (fun x : ℝ => x + c) (volume.restrict (Set.Ioc a b)) =
        volume.restrict (Set.Ioc (a + c) (b + c)) := by
    intro a b c
    ext s hs
    have hmc : Measurable (fun x : ℝ => x + c) := measurable_add_const c
    rw [Measure.map_apply hmc hs, Measure.restrict_apply (hmc hs), Measure.restrict_apply hs]
    have hpre : (fun x : ℝ => x + c) ⁻¹' s ∩ Set.Ioc a b =
        (fun x : ℝ => x + c) ⁻¹' (s ∩ Set.Ioc (a + c) (b + c)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply hmc (hs.inter measurableSet_Ioc),
      MeasureTheory.map_add_right_eq_self]
  have hL_meas : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1) 0)) := by
    have hmeas_shift : QuasiMeasurePreserving (fun x : ℝ => x + 1)
        (volume.restrict (Set.Ioc (-1) 0)) (volume.restrict (Set.Icc (-1) 1)) := by
      refine ⟨(measurable_add_const 1).aemeasurable, ?_⟩
      rw [hmap_shift (-1) 0 1, show (-1 : ℝ) + 1 = 0 by norm_num, zero_add]
      exact (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) le_rfl))
        le_rfl).absolutelyContinuous
    exact hg3_meas.comp_quasiMeasurePreserving hmeas_shift
  have hR_meas : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + (Y : ℂ) * I)))
      (volume.restrict (Set.Ioc 0 1)) := by
    have hmeas_shift : QuasiMeasurePreserving (fun x : ℝ => x - 1)
        (volume.restrict (Set.Ioc 0 1)) (volume.restrict (Set.Icc (-1) 1)) := by
      refine ⟨(measurable_sub_const 1).aemeasurable, ?_⟩
      have hmap : Measure.map (fun x : ℝ => x - 1) (volume.restrict (Set.Ioc 0 1)) =
          volume.restrict (Set.Ioc (-1) 0) := by
        simpa [sub_eq_add_neg] using hmap_shift 0 1 (-1)
      rw [hmap]
      exact (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (by norm_num)))
        le_rfl).absolutelyContinuous
    exact hg3_meas.comp_quasiMeasurePreserving hmeas_shift
  obtain ⟨fL, hfL_eq, hfL_rad, _, hfL_sem⟩ :=
    exists_schwartzMap_horPiece (by norm_num : (-1 : ℝ) ≤ 0) hY hC hL_meas
      (fun x hx => hg3_bd (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fR, hfR_eq, hfR_rad, _, hfR_sem⟩ :=
    exists_schwartzMap_horPiece (by norm_num : (0 : ℝ) ≤ 1) hY hC hR_meas
      (fun x hx => hg3_bd (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let f : 𝓢(E8, ℂ) :=
    (1 / 2 : ℂ) • ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup)
  refine ⟨f, fun x => ?_, ?_, fun p q => ?_⟩
  · have hcexp_vert : ∀ (c : ℝ) (u : ℝ), (0 : ℝ) < u →
        cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
          cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c u hu
      rw [← Complex.exp_add]
      congr 1
      have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      field_simp [hu0]; ring_nf; rw [Complex.I_sq]; ring
    have hfv_rel : ∀ c : ℝ,
        (∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
          cexp (π * I * ((c : ℂ) + I / (u : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =
        cexp (π * I * (c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) *
          ∫ u in Set.Ioi Y⁻¹, ((u : ℂ) ^ 4)⁻¹ * φ (ofComplex (I * (u : ℂ))) *
            cexp (-π * ((‖x‖ ^ 2 : ℝ) : ℂ) / (u : ℂ)) := by
      intro c
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hcexp_vert c u ((inv_pos.mpr hY).trans hu)]; ring
    simp only [f, TrectVal, TraysVal, TvertVal, ThorLVal, ThorRVal, TupVal, smul_apply, add_apply,
      sub_apply, smul_eq_mul, hfvM_eq, hfvP_eq, hfv0_eq, hfL_eq, hfR_eq, hfup_eq, hfv_rel]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, mul_neg, neg_mul, mul_one]
    ring
  · intro x y hxy
    simp only [f, smul_apply, add_apply, sub_apply, smul_eq_mul]
    rw [hfvM_rad x y hxy, hfvP_rad x y hxy, hfv0_rad x y hxy, hfL_rad x y hxy, hfR_rad x y hxy,
      hfup_rad x y hxy]
  · have hsign : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h2I : ‖(2 * I : ℂ)‖ = 2 := by simp
    have hsi : ‖(-s.sign * I : ℂ)‖ = 1 := by rw [norm_mul, norm_neg, hsign, Complex.norm_I, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hsem_f : SchwartzMap.seminorm ℝ p q f ≤
        (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
      have hsub_le : ∀ a b : 𝓢(E8, ℂ),
          SchwartzMap.seminorm ℝ p q (a - b) ≤
            SchwartzMap.seminorm ℝ p q a + SchwartzMap.seminorm ℝ p q b := fun a b => by
        rw [sub_eq_add_neg]
        exact (map_add_le_add _ a (-b)).trans (by rw [map_neg_eq_map])
      have hsmul_eq : ∀ (c : ℂ) (g : 𝓢(E8, ℂ)),
          SchwartzMap.seminorm ℝ p q (c • g) = ‖c‖ * SchwartzMap.seminorm ℝ p q g := fun c g => by
        rw [seminorm_real_eq_complex, seminorm_real_eq_complex, map_smul_eq_mul]
      calc SchwartzMap.seminorm ℝ p q f
          = (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR + (2 * I) • fup) := by
            rw [hsmul_eq, hhalf]
        _ ≤ (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL - fR) +
              SchwartzMap.seminorm ℝ p q ((2 * I) • fup)) := by
            gcongr; exact map_add_le_add _ _ _
        _ ≤ (1 / 2 : ℝ) * ((SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0) + fL) +
              SchwartzMap.seminorm ℝ p q fR) + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            gcongr
            · exact hsub_le _ _
            · rw [hsmul_eq, h2I]
        _ ≤ (1 / 2 : ℝ) * (((SchwartzMap.seminorm ℝ p q
              ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0)) + SchwartzMap.seminorm ℝ p q fL) +
              SchwartzMap.seminorm ℝ p q fR) + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            gcongr; exact map_add_le_add _ _ _
        _ ≤ (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
              2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
              SchwartzMap.seminorm ℝ p q fR + 2 * SchwartzMap.seminorm ℝ p q fup) := by
            have hv : SchwartzMap.seminorm ℝ p q ((-s.sign * I) • (fvM + fvP - (2 : ℂ) • fv0)) ≤
                SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP +
                  2 * SchwartzMap.seminorm ℝ p q fv0 := by
              rw [hsmul_eq, hsi, one_mul]
              calc SchwartzMap.seminorm ℝ p q (fvM + fvP - (2 : ℂ) • fv0)
                  ≤ SchwartzMap.seminorm ℝ p q (fvM + fvP) +
                      SchwartzMap.seminorm ℝ p q ((2 : ℂ) • fv0) := hsub_le _ _
                _ ≤ (SchwartzMap.seminorm ℝ p q fvM + SchwartzMap.seminorm ℝ p q fvP) +
                      2 * SchwartzMap.seminorm ℝ p q fv0 := by
                    gcongr
                    · exact map_add_le_add _ _ _
                    · rw [hsmul_eq, h2]
            linarith
    have hT0 : 0 < T := (inv_pos.mpr hY).trans_le hTi
    have hvm := hfvM_sem p q; have hvp := hfvP_sem p q; have hv0 := hfv0_sem p q
    have hL' := hfL_sem p q; have hR' := hfR_sem p q; have hu' := hfup_sem p q
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
      sub_neg_eq_add, zero_add, sub_zero, mul_one, inv_inv] at hvm hvp hv0 hL' hR'
    have hK1 := schwartzGaussianConst_pos 8 p q (mul_pos Real.pi_pos (inv_pos.mpr hT0))
    have hseg0 : schwartzGaussianConst 8 p q (π * T⁻¹) * (T - Y⁻¹) * (Y ^ 4 * C) *
          Real.exp (π * T⁻¹) * (1 + π * Y) ^ q ≤
        schwartzGaussianConst 8 p q (π * T⁻¹) * (T - Y⁻¹) * (Y ^ 4 * C) *
          Real.exp (π * T⁻¹) * (1 + π * (1 + Y)) ^ q := by
      have : 0 ≤ T - Y⁻¹ := by linarith
      gcongr; linarith
    have htail0 : vertDetourTailK T 0 p q ≤ vertDetourTailK T 1 p q := by
      simp only [vertDetourTailK]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ measurableSet_Ioi
        fun u hu => ?_) (schwartzGaussianConst_pos 8 p q Real.pi_pos).le
      · exact (((exp_neg_integrableOn_Ioi T (half_pos Real.pi_pos)).const_mul (T⁻¹ ^ 4)).mul_const
          _)
      · exact (((exp_neg_integrableOn_Ioi T (half_pos Real.pi_pos)).const_mul (T⁻¹ ^ 4)).mul_const
          _)
      · gcongr; simp
    have hCt' : 0 ≤ vertDetourTailK T 0 p q * Ct := by
      have : 0 ≤ vertDetourTailK T 0 p q := by
        simp only [vertDetourTailK]
        exact mul_nonneg (schwartzGaussianConst_pos 8 p q Real.pi_pos).le
          (setIntegral_nonneg measurableSet_Ioi fun u hu => by positivity)
      positivity
    have htail0' : vertDetourTailK T 0 p q * Ct ≤ vertDetourTailK T 1 p q * Ct :=
      mul_le_mul_of_nonneg_right htail0 hCt
    have hm1 : vertDetourTailK T (-1) p q = vertDetourTailK T 1 p q := by
      simp only [vertDetourTailK, abs_neg]
    dsimp only [trectSplitSegK, trectSplitTailK]
    rw [hm1] at hvm
    linarith


/-- Segment part of the seminorm constant of `exists_schwartzMap_TrectDetourBoth_bd`. -/
private def trectDBSegK (Ytop : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  (1 / 2 : ℝ) * (vertDetourSegK 1 Ytop (-1) p q + vertDetourSegK 1 Ytop 1 p q +
    2 * vertDetourSegK 1 Ytop 0 p q +
    2 * (schwartzGaussianConst 8 p q π * Real.exp π * (1 + π * (1 + 1)) ^ q) +
    upDetourSegK 1 Ytop p q)

/-- Ray part of the seminorm constant of `exists_schwartzMap_TrectDetourBoth_bd`. -/
private def trectDBTailK (Ytop : ℝ) : ℕ → ℕ → ℝ := fun p q =>
  (1 / 2 : ℝ) * (vertDetourTailK Ytop (-1) p q + vertDetourTailK Ytop 1 p q +
    2 * vertDetourTailK Ytop 0 p q + upDetourTailK Ytop p q)

/-- Quantitative constructor for the both-detoured operator at height `1`, with separate
constants `C` (segments, base line) and `Ct` (the ray above `Ytop`). -/
private lemma exists_schwartzMap_TrectDetourBoth_bd (s : Sector) {Ytop C Ct : ℝ}
    (hYtop : 1 < Ytop) (hC : 0 ≤ C) (hCt : 0 ≤ Ct) {φ g3 : ℍ → ℂ}
    (hbot_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (hbot_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + I))‖ ≤ C)
    (hleft_meas : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc 1 Ytop)))
    (hleft_bd : ∀ y ∈ Set.Ioc 1 Ytop, ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C)
    (htop_meas : AEStronglyMeasurable (fun x : ℝ => φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)))
    (htop_bd : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0, ‖φ (ofComplex ((x : ℂ) + (Ytop : ℂ) * I))‖ ≤ C)
    (hray_meas : AEStronglyMeasurable (fun u : ℝ => φ (ofComplex (I * (u : ℂ))))
      (volume.restrict (Set.Ioi Ytop)))
    (hray_bd : ∀ u ∈ Set.Ioi Ytop, ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u))
    (hg3_meas : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + I)))
      (volume.restrict (Set.Icc (-1) 1)))
    (hg3_bd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + I))‖ ≤ C) :
    ∃ f : 𝓢(E8, ℂ), (∀ x, f x = TrectDetourBothVal s 1 Ytop φ g3 (‖x‖ ^ 2)) ∧ Radial f ∧
      ∀ p q, SchwartzMap.seminorm ℝ p q f ≤
        trectDBSegK Ytop p q * C + trectDBTailK Ytop p q * Ct := by
  have hray_ae : ∀ᵐ (u : ℝ) ∂(volume.restrict (Set.Ioi Ytop)),
      ‖φ (ofComplex (I * (u : ℂ)))‖ ≤ Ct * Real.exp (-π * u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hray_bd u hu
  have hY1 : (1 : ℝ)⁻¹ < Ytop := by simpa using hYtop
  have hbm : AEStronglyMeasurable
      (fun x : ℝ => φ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ)⁻¹ * I)))
      (volume.restrict (Set.Ioc (-1 / 3 : ℝ) 0)) := by simpa using hbot_meas
  have hbb : ∀ x ∈ Set.Ioc (-1 / 3 : ℝ) 0,
      ‖φ (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ)⁻¹ * I))‖ ≤ C := fun x hx => by
    simpa using hbot_bd x hx
  have hlm : AEStronglyMeasurable (fun y : ℝ => φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I)))
      (volume.restrict (Set.Ioc (1 : ℝ)⁻¹ Ytop)) := by rw [inv_one]; exact hleft_meas
  have hlb : ∀ y ∈ Set.Ioc (1 : ℝ)⁻¹ Ytop, ‖φ (ofComplex ((-1 / 3 : ℂ) + (y : ℂ) * I))‖ ≤ C := by
    rw [inv_one]; exact hleft_bd
  obtain ⟨fvm, hfvm_eq, hfvm_rad, hfvm_sem⟩ := exists_schwartzMap_vertDetourPiece_two s one_pos
    hY1 hC hCt (-1) hbm hbb hlm hlb htop_meas htop_bd hray_meas hray_ae
  obtain ⟨fvp, hfvp_eq, hfvp_rad, hfvp_sem⟩ := exists_schwartzMap_vertDetourPiece_two s one_pos
    hY1 hC hCt 1 hbm hbb hlm hlb htop_meas htop_bd hray_meas hray_ae
  obtain ⟨fv0, hfv0_eq, hfv0_rad, hfv0_sem⟩ := exists_schwartzMap_vertDetourPiece_two s one_pos
    hY1 hC hCt 0 hbm hbb hlm hlb htop_meas htop_bd hray_meas hray_ae
  obtain ⟨fup, hfup_eq, hfup_rad, hfup_sem⟩ := exists_schwartzMap_upDetourPiece_two one_pos hYtop
    hC hCt (by simpa using hbot_meas) (fun x hx => by simpa using hbot_bd x hx) hleft_meas hleft_bd
    htop_meas htop_bd hray_meas hray_ae
  have hg3' : AEStronglyMeasurable (fun x : ℝ => g3 (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)))
      (volume.restrict (Set.Icc (-1) 1)) := by simpa using hg3_meas
  have hg3b : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g3 (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C :=
    fun x hx => by simpa using hg3_bd x hx
  have hg3_meas_L : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x + 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)))
      (volume.restrict (Set.Ioc (-1) 0)) :=
    hg3'.comp_quasiMeasurePreserving qmp_add_one_Ioc_Icc
  have hg3_meas_R : AEStronglyMeasurable
      (fun x : ℝ => g3 (ofComplex (((x - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)))
      (volume.restrict (Set.Ioc 0 1)) :=
    hg3'.comp_quasiMeasurePreserving qmp_sub_one_Ioc_Icc
  obtain ⟨fL, hfL_eq, hfL_rad, _, hfL_sem⟩ := exists_schwartzMap_horPiece
    (a := -1) (b := 0) (Y := 1) (by norm_num) one_pos hC hg3_meas_L
    (fun x hx => hg3b (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨fR, hfR_eq, hfR_rad, _, hfR_sem⟩ := exists_schwartzMap_horPiece
    (a := 0) (b := 1) (Y := 1) (by norm_num) one_pos hC hg3_meas_R
    (fun x hx => hg3b (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let f : 𝓢(E8, ℂ) := (1 / 2 : ℂ) • (fvm + fvp - (2 : ℂ) • fv0 + fL - fR + fup)
  refine ⟨f, fun x => ?_, fun x y hxy => ?_, fun p q => ?_⟩
  · simp only [f, smul_apply, add_apply, sub_apply, smul_eq_mul, hfvm_eq, hfvp_eq, hfv0_eq,
      hfL_eq, hfR_eq, hfup_eq, TrectDetourBothVal, ThorLVal, ThorRVal]
    have h0 : cexp (π * I * ((0 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) = 1 := by simp
    have hm : cexp (π * I * ((-1 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        cexp (-π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    have hp : cexp (π * I * ((1 : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
        cexp (π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [h0, hm, hp]; ring
  · simp only [f, smul_apply, add_apply, sub_apply, hfvm_rad x y hxy, hfvp_rad x y hxy,
      hfv0_rad x y hxy, hfL_rad x y hxy, hfR_rad x y hxy, hfup_rad x y hxy]
  · have htri : SchwartzMap.seminorm ℝ p q f ≤
        (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvm + SchwartzMap.seminorm ℝ p q fvp +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + SchwartzMap.seminorm ℝ p q fup) := by
      rw [seminorm_smul_complex, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      gcongr
      have h1 := map_add_le_add (SchwartzMap.seminorm ℝ p q)
        (fvm + fvp - (2 : ℂ) • fv0 + fL - fR) fup
      have h2 := map_sub_le_add (SchwartzMap.seminorm ℝ p q)
        (fvm + fvp - (2 : ℂ) • fv0 + fL) fR
      have h3 := map_add_le_add (SchwartzMap.seminorm ℝ p q) (fvm + fvp - (2 : ℂ) • fv0) fL
      have h4 := map_sub_le_add (SchwartzMap.seminorm ℝ p q) (fvm + fvp) ((2 : ℂ) • fv0)
      have h5 := map_add_le_add (SchwartzMap.seminorm ℝ p q) fvm fvp
      have h2v : SchwartzMap.seminorm ℝ p q ((2 : ℂ) • fv0) =
          2 * SchwartzMap.seminorm ℝ p q fv0 := by rw [seminorm_smul_complex]; norm_num
      linarith
    have hL' := hfL_sem p q; have hR' := hfR_sem p q
    simp only [abs_neg, abs_one, abs_zero, max_eq_left zero_le_one, max_eq_right zero_le_one,
      sub_neg_eq_add, zero_add, sub_zero, mul_one] at hL' hR'
    have hm' := hfvm_sem p q; have hp' := hfvp_sem p q; have h0' := hfv0_sem p q
    have hu' := hfup_sem p q
    refine htri.trans ?_
    set H := schwartzGaussianConst 8 p q π * Real.exp π * (1 + π * (1 + 1)) ^ q
    have hL'' : SchwartzMap.seminorm ℝ p q fL ≤ H * C := by
      refine hL'.trans (le_of_eq ?_); simp only [H]; ring
    have hR'' : SchwartzMap.seminorm ℝ p q fR ≤ H * C := by
      refine hR'.trans (le_of_eq ?_); simp only [H]; ring
    calc (1 / 2 : ℝ) * (SchwartzMap.seminorm ℝ p q fvm + SchwartzMap.seminorm ℝ p q fvp +
          2 * SchwartzMap.seminorm ℝ p q fv0 + SchwartzMap.seminorm ℝ p q fL +
          SchwartzMap.seminorm ℝ p q fR + SchwartzMap.seminorm ℝ p q fup)
        ≤ (1 / 2 : ℝ) * ((vertDetourSegK 1 Ytop (-1) p q * C + vertDetourTailK Ytop (-1) p q * Ct) +
          (vertDetourSegK 1 Ytop 1 p q * C + vertDetourTailK Ytop 1 p q * Ct) +
          2 * (vertDetourSegK 1 Ytop 0 p q * C + vertDetourTailK Ytop 0 p q * Ct) + H * C + H * C +
          (upDetourSegK 1 Ytop p q * C + upDetourTailK Ytop p q * Ct)) := by gcongr
      _ = trectDBSegK Ytop p q * C + trectDBTailK Ytop p q * Ct := by
        simp only [trectDBSegK, trectDBTailK, H]; ring


/-! #### Polynomial growth of the seminorm constants -/

private lemma schwartzGaussianConst_anti (p q : ℕ) {l₁ l₂ : ℝ} (h₂ : 0 < l₂) (h : l₂ ≤ l₁) :
    schwartzGaussianConst 8 p q l₁ ≤ schwartzGaussianConst 8 p q l₂ := by
  have hK := (norm_iteratedFDeriv_gaussian_le 8 q).choose_spec.choose_spec.1
  have h₁ : 0 < l₁ := h₂.trans_le h
  simp only [schwartzGaussianConst]
  gcongr

private lemma exists_schwartzGaussianConst_bound (p q : ℕ) : ∃ (A : ℝ) (m : ℕ), 0 ≤ A ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ π → schwartzGaussianConst 8 p q lam ≤ A * lam⁻¹ ^ m := by
  have hK := (norm_iteratedFDeriv_gaussian_le 8 q).choose_spec.choose_spec.1
  set K := (norm_iteratedFDeriv_gaussian_le 8 q).choose_spec.choose
  set m := p + (norm_iteratedFDeriv_gaussian_le 8 q).choose * q
  refine ⟨K * (2 ^ m * (π ^ m + (m.factorial : ℝ))), m, by positivity, fun lam h1 h2 => ?_⟩
  simp only [schwartzGaussianConst]
  change K * (2 ^ m * (1 + (m.factorial : ℝ) * lam⁻¹ ^ m)) ≤ _
  have hone : (1 : ℝ) ≤ π ^ m * lam⁻¹ ^ m := by
    rw [← mul_pow]; exact one_le_pow₀ (by rw [le_mul_inv_iff₀ h1]; linarith)
  have : 1 + (m.factorial : ℝ) * lam⁻¹ ^ m ≤ (π ^ m + (m.factorial : ℝ)) * lam⁻¹ ^ m := by
    nlinarith
  calc K * (2 ^ m * (1 + (m.factorial : ℝ) * lam⁻¹ ^ m))
      ≤ K * (2 ^ m * ((π ^ m + (m.factorial : ℝ)) * lam⁻¹ ^ m)) := by gcongr
    _ = K * (2 ^ m * (π ^ m + (m.factorial : ℝ))) * lam⁻¹ ^ m := by ring

/-- Polynomial growth of the segment constants, uniformly for `T ≥ 1`. -/
private lemma exists_segK_poly (p q : ℕ) : ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T →
    trectDBSegK T p q ≤ A * (1 + T) ^ N ∧ trectSplitSegK 1 T p q ≤ A * (1 + T) ^ N := by
  obtain ⟨A₀, m, hA₀, hG⟩ := exists_schwartzGaussianConst_bound p q
  set G₀ := schwartzGaussianConst 8 p q π
  have hG₀ : 0 < G₀ := schwartzGaussianConst_pos 8 p q Real.pi_pos
  set B : ℝ := (1 + π * 2) ^ q * Real.exp π
  have hB : 0 < B := by positivity
  refine ⟨(4 * A₀ + 8 * G₀) * B * 4 ^ q, 2 * m + q + 1, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hX : (1 : ℝ) ≤ 1 + T := by linarith
  set X := 1 + T
  -- elementary factor bounds
  have hlin : 2 / 3 + (T - (1 : ℝ)⁻¹) ≤ X := by simp only [inv_one, X]; linarith
  have hlin' : T - (1 : ℝ)⁻¹ ≤ X := by simp only [inv_one, X]; linarith
  have hlin'' : 2 / 3 + (T - 1) ≤ X := by simp only [X]; linarith
  have hlin3 : T - 1 ≤ X := by simp only [X]; linarith
  have hpi4 : π ≤ 4 := Real.pi_le_four
  have hq1 : ∀ c : ℝ, |c| ≤ 1 → (1 + π * (|c| + 1)) ^ q ≤ (1 + π * 2) ^ q := fun c hc => by
    gcongr; linarith
  have hupq : (1 + π * (1 / 3 + T)) ^ q ≤ 4 ^ q * X ^ q := by
    rw [← mul_pow]; gcongr; simp only [X]; nlinarith [Real.pi_pos]
  have hupq' : (1 + π * T) ^ q ≤ 4 ^ q * X ^ q := by
    rw [← mul_pow]; gcongr; simp only [X]; nlinarith [Real.pi_pos]
  -- the two `G` factors
  have hGbd : ∀ lam : ℝ, 0 < lam → lam ≤ π → lam⁻¹ ≤ X ^ 2 →
      schwartzGaussianConst 8 p q lam ≤ A₀ * X ^ (2 * m) := fun lam h1 h2 h3 => by
    refine (hG _ h1 h2).trans ?_
    rw [pow_mul]; gcongr
  have hGv : schwartzGaussianConst 8 p q (π * ((1 : ℝ)⁻¹ / ((1 / 3 : ℝ) ^ 2 + T ^ 2))) ≤
      A₀ * X ^ (2 * m) := by
    refine hGbd _ (by positivity) ?_ ?_
    · rw [inv_one, mul_le_iff_le_one_right Real.pi_pos, div_le_one (by positivity)]; nlinarith
    · have e : (π * ((1 : ℝ)⁻¹ / ((1 / 3 : ℝ) ^ 2 + T ^ 2)))⁻¹ =
          ((1 / 3 : ℝ) ^ 2 + T ^ 2) / π := by field_simp
      rw [e, div_le_iff₀ Real.pi_pos]; simp only [X]
      nlinarith [Real.two_le_pi]
  have hGT : schwartzGaussianConst 8 p q (π * T⁻¹) ≤ A₀ * X ^ (2 * m) := by
    refine hGbd _ (by positivity) ?_ ?_
    · rw [mul_le_iff_le_one_right Real.pi_pos]; exact inv_le_one_of_one_le₀ hT
    · rw [mul_inv, inv_inv]
      have : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
      simp only [X]; nlinarith
  have hpow : ∀ a : ℕ, a ≤ 2 * m + q + 1 → X ^ a ≤ X ^ (2 * m + q + 1) :=
    fun a ha => pow_le_pow_right₀ hX ha
  have hXN : 1 ≤ X ^ (2 * m + q + 1) := one_le_pow₀ hX
  have he1 : Real.exp π ≤ B := le_mul_of_one_le_left (Real.exp_pos _).le
    (one_le_pow₀ (by linarith [Real.pi_pos]))
  have h4q : (1 : ℝ) ≤ 4 ^ q := one_le_pow₀ (by norm_num)
  -- the detoured vertical segment constant
  have hV : ∀ c : ℝ, |c| ≤ 1 → vertDetourSegK 1 T c p q ≤ A₀ * B * X ^ (2 * m + q + 1) := by
    intro c hc
    have hexp : Real.exp (π * ((1 : ℝ)⁻¹ / ((1 / 3 : ℝ) ^ 2 + T ^ 2))) ≤ Real.exp π := by
      gcongr; rw [inv_one, mul_le_iff_le_one_right Real.pi_pos, div_le_one (by positivity)]
      nlinarith
    simp only [vertDetourSegK, one_pow, mul_one]
    calc schwartzGaussianConst 8 p q (π * ((1 : ℝ)⁻¹ / ((1 / 3 : ℝ) ^ 2 + T ^ 2))) *
          (2 / 3 + (T - (1 : ℝ)⁻¹)) * Real.exp (π * ((1 : ℝ)⁻¹ / ((1 / 3 : ℝ) ^ 2 + T ^ 2))) *
          (1 + π * (|c| + 1)) ^ q
        ≤ (A₀ * X ^ (2 * m)) * X * Real.exp π * (1 + π * 2) ^ q := by
          have h0 : 0 ≤ 2 / 3 + (T - (1 : ℝ)⁻¹) := by rw [inv_one]; linarith
          have h1 : 0 ≤ schwartzGaussianConst 8 p q
              (π * ((1 : ℝ)⁻¹ / ((1 / 3 : ℝ) ^ 2 + T ^ 2))) :=
            (schwartzGaussianConst_pos 8 p q (by positivity)).le
          gcongr
          linarith [abs_nonneg c]
      _ = A₀ * B * X ^ (2 * m + 1) := by simp only [B]; ring
      _ ≤ A₀ * B * X ^ (2 * m + q + 1) := 
          mul_le_mul_of_nonneg_left (hpow (2 * m + 1) (by omega)) (by positivity)
  have hU : upDetourSegK 1 T p q ≤ 2 * G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by
    simp only [upDetourSegK, mul_one]
    calc 2 * G₀ * (2 / 3 + (T - 1)) * Real.exp π * (1 + π * (1 / 3 + T)) ^ q
        ≤ 2 * G₀ * X * B * (4 ^ q * X ^ q) := by
          have h0 : 0 ≤ 2 / 3 + (T - 1) := by linarith
          gcongr
      _ = 2 * G₀ * B * 4 ^ q * X ^ (q + 1) := by ring
      _ ≤ 2 * G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := 
          mul_le_mul_of_nonneg_left (hpow (q + 1) (by omega)) (by positivity)
  have hH : G₀ * Real.exp π * (1 + π * (1 + 1)) ^ q ≤ G₀ * B * X ^ (2 * m + q + 1) := by
    have : G₀ * Real.exp π * (1 + π * (1 + 1)) ^ q = G₀ * B := by
      simp only [B]; ring_nf
    rw [this]; exact le_mul_of_one_le_right (by positivity) hXN
  have hA₀B : 0 ≤ A₀ * B * X ^ (2 * m + q + 1) := by positivity
  have hG₀B : 0 ≤ G₀ * B * X ^ (2 * m + q + 1) := by positivity
  refine ⟨?_, ?_⟩
  · have h1 := hV (-1) (by simp); have h2 := hV 1 (by simp); have h3 := hV 0 (by simp)
    simp only [trectDBSegK]
    have hG₀' : schwartzGaussianConst 8 p q π = G₀ := rfl
    rw [hG₀']
    have hB4 : G₀ * B * X ^ (2 * m + q + 1) ≤ G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by
      have := mul_le_mul_of_nonneg_left h4q hG₀B; nlinarith
    have hAB4 : A₀ * B * X ^ (2 * m + q + 1) ≤ A₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by
      have := mul_le_mul_of_nonneg_left h4q hA₀B; nlinarith
    have hp1 : 0 ≤ A₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by positivity
    have hp2 : 0 ≤ G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by positivity
    linear_combination (1/2 : ℝ) * h1 + (1/2 : ℝ) * h2 + h3 + hH + (1/2 : ℝ) * hU + 2 * hAB4 +
      hB4 + 2 * hp1 + 6 * hp2
  · have hT' : schwartzGaussianConst 8 p q (π * T⁻¹) * (T - (1 : ℝ)⁻¹) * (1 : ℝ) ^ 4 *
        Real.exp (π * T⁻¹) * (1 + π * (1 + 1)) ^ q ≤ A₀ * B * X ^ (2 * m + q + 1) := by
      have hexp : Real.exp (π * T⁻¹) ≤ Real.exp π := by
        gcongr; rw [mul_le_iff_le_one_right Real.pi_pos]; exact inv_le_one_of_one_le₀ hT
      have h0 : 0 ≤ T - (1 : ℝ)⁻¹ := by rw [inv_one]; linarith
      calc schwartzGaussianConst 8 p q (π * T⁻¹) * (T - (1 : ℝ)⁻¹) * (1 : ℝ) ^ 4 *
            Real.exp (π * T⁻¹) * (1 + π * (1 + 1)) ^ q
          ≤ (A₀ * X ^ (2 * m)) * X * 1 * Real.exp π * (1 + π * 2) ^ q := by
            have h1 : 0 ≤ schwartzGaussianConst 8 p q (π * T⁻¹) :=
              (schwartzGaussianConst_pos 8 p q (by positivity)).le
            gcongr
            all_goals norm_num
        _ = A₀ * B * X ^ (2 * m + 1) := by simp only [B]; ring
        _ ≤ A₀ * B * X ^ (2 * m + q + 1) := 
            mul_le_mul_of_nonneg_left (hpow (2 * m + 1) (by omega)) (by positivity)
    have hU' : schwartzGaussianConst 8 p q (π * 1) * (T - 1) * Real.exp (π * 1) *
        (1 + π * T) ^ q ≤ G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by
      simp only [mul_one]
      calc G₀ * (T - 1) * Real.exp π * (1 + π * T) ^ q ≤ G₀ * X * B * (4 ^ q * X ^ q) := by
            have h0 : 0 ≤ T - 1 := by linarith
            gcongr
        _ = G₀ * B * 4 ^ q * X ^ (q + 1) := by ring
        _ ≤ G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := 
            mul_le_mul_of_nonneg_left (hpow (q + 1) (by omega)) (by positivity)
    have hH' : schwartzGaussianConst 8 p q (π * 1) * Real.exp (π * 1) * (1 + π * (1 + 1)) ^ q ≤
        G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by
      simp only [mul_one]
      refine hH.trans ?_
      have := mul_le_mul_of_nonneg_left h4q hG₀B; nlinarith
    have hAB4 : A₀ * B * X ^ (2 * m + q + 1) ≤ A₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by
      have := mul_le_mul_of_nonneg_left h4q hA₀B; nlinarith
    have hp1 : 0 ≤ A₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by positivity
    have hp2 : 0 ≤ G₀ * B * 4 ^ q * X ^ (2 * m + q + 1) := by positivity
    simp only [trectSplitSegK]
    linear_combination 2 * hT' + hH' + hU' + 2 * hAB4 + 2 * hp1 + 6 * hp2

/-! #### Tail constants decay like `e^{-πT/4}` -/

private lemma vertDetourTailK_mul_exp_le (p q : ℕ) {T c : ℝ} (hT : 1 ≤ T) (hc : |c| ≤ 1) :
    vertDetourTailK T c p q * Real.exp (π / 4 * T) ≤
      schwartzGaussianConst 8 p q π * ((1 + π * 2) ^ q * (2 / π)) := by
  have hT0 : 0 < T := by linarith
  have hTi : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hint : ∀ K : ℝ, ∫ u in Set.Ioi T, T⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * K =
      T⁻¹ ^ 4 * K * (Real.exp (-(π / 2) * T) * (2 / π)) := by
    intro K
    have e : (fun u => T⁻¹ ^ 4 * Real.exp (-(π / 2) * u) * K) =
        fun u => (T⁻¹ ^ 4 * K) * Real.exp (-(π / 2) * u) := by funext u; ring
    rw [e, integral_const_mul,
      integral_exp_mul_Ioi (by linarith [Real.pi_pos] : -(π / 2) < 0)]
    have := Real.pi_pos.ne'
    field_simp
  simp only [vertDetourTailK]
  rw [hint]
  have hK : (1 + π * (|c| + T⁻¹)) ^ q ≤ (1 + π * 2) ^ q := by
    gcongr; linarith
  have hT4 : T⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (by positivity) hTi
  have hexp : Real.exp (-(π / 2) * T) * Real.exp (π / 4 * T) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hG := (schwartzGaussianConst_pos 8 p q Real.pi_pos).le
  calc schwartzGaussianConst 8 p q π * (T⁻¹ ^ 4 * (1 + π * (|c| + T⁻¹)) ^ q *
        (Real.exp (-(π / 2) * T) * (2 / π))) * Real.exp (π / 4 * T)
      = schwartzGaussianConst 8 p q π * (T⁻¹ ^ 4 * (1 + π * (|c| + T⁻¹)) ^ q * (2 / π) *
          (Real.exp (-(π / 2) * T) * Real.exp (π / 4 * T))) := by ring
    _ ≤ schwartzGaussianConst 8 p q π * (1 * (1 + π * 2) ^ q * (2 / π) * 1) := by
        gcongr
    _ = _ := by ring

private lemma one_add_pi_mul_pow_le (q : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + π * t) ^ q ≤ 8 ^ q * (q.factorial : ℝ) * Real.exp (1 / 8) * Real.exp (π / 8 * t) := by
  have h := Real.pow_div_factorial_le_exp (x := (1 + π * t) / 8) (by positivity) q
  have hf : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ hf, div_pow] at h
  have e : Real.exp ((1 + π * t) / 8) = Real.exp (1 / 8) * Real.exp (π / 8 * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e] at h
  have h8 : (0 : ℝ) < 8 ^ q := by positivity
  calc (1 + π * t) ^ q = 8 ^ q * ((1 + π * t) ^ q / 8 ^ q) := by field_simp
    _ ≤ 8 ^ q * (Real.exp (1 / 8) * Real.exp (π / 8 * t) * (q.factorial : ℝ)) := by gcongr
    _ = _ := by ring

private lemma upDetourTailK_mul_exp_le (p q : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    upDetourTailK T p q * Real.exp (π / 4 * T) ≤
      2 * schwartzGaussianConst 8 p q π *
        (8 ^ q * (q.factorial : ℝ) * Real.exp (1 / 8) * (8 / (3 * π))) := by
  have hT0 : 0 < T := by linarith
  set L : ℝ := 8 ^ q * (q.factorial : ℝ) * Real.exp (1 / 8)
  have hL : 0 ≤ L := by positivity
  have hmono : ∫ t in Set.Ioi T, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q ≤
      ∫ t in Set.Ioi T, L * Real.exp (-(3 * π / 8) * t) := by
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have : 0 ≤ t := hT0.le.trans (le_of_lt ht)
      positivity
    · exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) T).const_mul L
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 ≤ t := hT0.le.trans (le_of_lt ht)
      have h := one_add_pi_mul_pow_le q ht0
      have e : Real.exp (-(3 * π / 8) * t) = Real.exp (-(π / 2) * t) * Real.exp (π / 8 * t) := by
        rw [← Real.exp_add]; ring_nf
      simp only
      rw [e]
      calc Real.exp (-(π / 2) * t) * (1 + π * t) ^ q
          ≤ Real.exp (-(π / 2) * t) * (L * Real.exp (π / 8 * t)) := by gcongr
        _ = _ := by ring
  have hval : ∫ t in Set.Ioi T, L * Real.exp (-(3 * π / 8) * t) =
      L * (Real.exp (-(3 * π / 8) * T) * (8 / (3 * π))) := by
    rw [integral_const_mul,
      integral_exp_mul_Ioi (by linarith [Real.pi_pos] : -(3 * π / 8) < 0)]
    have := Real.pi_pos.ne'
    field_simp
  rw [hval] at hmono
  have hGa : schwartzGaussianConst 8 p q (π * T) ≤ schwartzGaussianConst 8 p q π :=
    schwartzGaussianConst_anti p q Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le hT)
  have hGp := (schwartzGaussianConst_pos 8 p q (by positivity : 0 < π * T)).le
  have hG2 : 0 ≤ 2 * schwartzGaussianConst 8 p q π :=
    mul_nonneg (by norm_num) (schwartzGaussianConst_pos 8 p q Real.pi_pos).le
  have hexp : Real.exp (-(3 * π / 8) * T) * Real.exp (π / 4 * T) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hI0 : 0 ≤ ∫ t in Set.Ioi T, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have : 0 ≤ t := hT0.le.trans (le_of_lt ht)
    positivity
  simp only [upDetourTailK]
  calc 2 * schwartzGaussianConst 8 p q (π * T) *
        (∫ t in Set.Ioi T, Real.exp (-(π / 2) * t) * (1 + π * t) ^ q) * Real.exp (π / 4 * T)
      ≤ 2 * schwartzGaussianConst 8 p q π *
          (L * (Real.exp (-(3 * π / 8) * T) * (8 / (3 * π)))) * Real.exp (π / 4 * T) := by
        gcongr
    _ = 2 * schwartzGaussianConst 8 p q π * (L * (8 / (3 * π)) *
          (Real.exp (-(3 * π / 8) * T) * Real.exp (π / 4 * T))) := by ring
    _ ≤ 2 * schwartzGaussianConst 8 p q π * (L * (8 / (3 * π)) * 1) := by gcongr
    _ = _ := by simp only [L]; ring

/-- The ray constants times `e^{πT/4}` stay bounded for `T ≥ 1`. -/
private lemma exists_tailK_bound (p q : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T →
    trectDBTailK T p q * Real.exp (π / 4 * T) ≤ A ∧
      trectSplitTailK T p q * Real.exp (π / 4 * T) ≤ A := by
  set V := schwartzGaussianConst 8 p q π * ((1 + π * 2) ^ q * (2 / π))
  set U := 2 * schwartzGaussianConst 8 p q π *
    (8 ^ q * (q.factorial : ℝ) * Real.exp (1 / 8) * (8 / (3 * π)))
  have hG := (schwartzGaussianConst_pos 8 p q Real.pi_pos).le
  have hV : 0 ≤ V := by positivity
  have hU : 0 ≤ U := by positivity
  refine ⟨4 * V + U, by positivity, fun T hT => ⟨?_, ?_⟩⟩
  · have h1 := vertDetourTailK_mul_exp_le p q hT (c := -1) (by simp)
    have h2 := vertDetourTailK_mul_exp_le p q hT (c := 1) (by simp)
    have h3 := vertDetourTailK_mul_exp_le p q hT (c := 0) (by simp)
    have h4 := upDetourTailK_mul_exp_le p q hT
    simp only [trectDBTailK]
    linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2 + h3 + (1 / 2 : ℝ) * h4 + 2 * hV +
      (1 / 2 : ℝ) * hU
  · have h2 := vertDetourTailK_mul_exp_le p q hT (c := 1) (by simp)
    have h4 := upDetourTailK_mul_exp_le p q hT
    simp only [trectSplitTailK]
    linear_combination 2 * h2 + h4 + 2 * hV

/-! #### Uniform kernel bounds -/

private lemma PS_bound_full {CI c : ℝ} (hc : 0 < c) (hCI : 0 < CI)
    (hpsiI : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI z‖ ≤ CI * Real.exp (-π * z.im))
    {τ z : ℍ} (hτ : 1 / 2 ≤ τ.im) (hz : 1 / 2 ≤ z.im) (hD : DenomLowerBound c τ z) :
    ‖PS τ z‖ * (c * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im))) ≤
      (16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) *
        Real.exp (-π * τ.im) * Real.exp (-π * z.im) := by
  obtain ⟨-, -, hD3⟩ := hD
  have hKS1_ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • z) := fun heq => by
    rw [heq, sub_self, zero_mul, norm_zero] at hD3
    linarith [mul_pos hc (add_pos (Real.exp_pos (-2 * π * τ.im)) (Real.exp_pos (-2 * π * z.im)))]
  have hKS2_ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) := fun heq => by
    rw [heq, sub_self, mul_zero, norm_zero] at hD3
    linarith [mul_pos hc (add_pos (Real.exp_pos (-2 * π * τ.im)) (Real.exp_pos (-2 * π * z.im)))]
  rw [PS_eq_cusp_factor τ z hKS1_ne hKS2_ne, norm_div, norm_mul]
  have h3τ : ‖theta3 τ ^ 4‖ ≤ 16 := by
    have h3 := (norm_theta3_bounds_of_half_le hτ).2
    rw [norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have h2τ := (norm_theta2_pow_four_bounds_of_half_le hτ).2
  have hKτS := (norm_K2_S_bounds_of_half_le hτ).2.1
  obtain ⟨hQA, hQB⟩ := norm_thetaQA_thetaQB_le_of_half_le hz
  obtain ⟨_, hKS1, _, hKS2⟩ := norm_K2_S_bounds_of_half_le hz
  have hI := hpsiI z hz
  have heτ1 : Real.exp (-π * τ.im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [Real.pi_pos, τ.im_pos])
  have hnum : ‖psiI z * K2 (ModularGroup.S • τ) -
      (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
        thetaQB z * K2 (ModularGroup.S • z))‖ ≤
      (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im) := by
    have ht1 := norm_sub_le (psiI z * K2 (ModularGroup.S • τ))
      (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) - thetaQB z * K2 (ModularGroup.S • z))
    have ht2 := norm_sub_le (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))
      (thetaQB z * K2 (ModularGroup.S • z))
    rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
    have hm1 : ‖psiI z‖ * ‖K2 (ModularGroup.S • τ)‖ ≤
        (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) := by gcongr
    have hm1' : (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) ≤
        CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by
      calc (CI * Real.exp (-π * z.im)) * ((2 : ℝ) ^ 36 * Real.exp (-π * τ.im))
          = CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) * Real.exp (-π * τ.im) := by ring
        _ ≤ CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) * 1 := by gcongr
        _ = CI * (2 : ℝ) ^ 36 * Real.exp (-π * z.im) := by ring
    have hm2 : ‖thetaQA z‖ * ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ ≤
        (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
    have hm3 : ‖thetaQB z‖ * ‖K2 (ModularGroup.S • z)‖ ≤
        (2 : ℝ) ^ 32 * ((2 : ℝ) ^ 36 * Real.exp (-π * z.im)) := by gcongr
    linarith only [ht1, ht2, hm1, hm1', hm2, hm3]
  have h32 : ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ ≤ 16 * 81 * Real.exp (-π * τ.im) := by
    rw [norm_mul]
    calc ‖theta3 τ ^ 4‖ * ‖theta2 τ ^ 4‖ ≤ 16 * (81 * Real.exp (-π * τ.im)) := by gcongr
      _ = 16 * 81 * Real.exp (-π * τ.im) := by ring
  have hd_ge : c * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)) ≤
      ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
        (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ := hD3
  have hd_pos : 0 < ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
        (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ :=
    lt_of_lt_of_le (by positivity) hd_ge
  calc ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ *
        ‖psiI z * K2 (ModularGroup.S • τ) -
          (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
            thetaQB z * K2 (ModularGroup.S • z))‖ /
        ‖(K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)) *
          (K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)))‖ *
        (c * (Real.exp (-2 * π * τ.im) + Real.exp (-2 * π * z.im)))
      ≤ ‖theta3 τ ^ 4 * theta2 τ ^ 4‖ *
        ‖psiI z * K2 (ModularGroup.S • τ) -
          (thetaQA z * K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z)) -
            thetaQB z * K2 (ModularGroup.S • z))‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
        exact mul_le_mul_of_nonneg_left hd_ge (by positivity)
    _ ≤ (16 * 81 * Real.exp (-π * τ.im)) *
          ((CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) * Real.exp (-π * z.im)) := by
        gcongr
    _ = (16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) *
          Real.exp (-π * τ.im) * Real.exp (-π * z.im) := by ring

private lemma H2_le_of_den {c : ℝ} (hc : 0 < c) {τ z : ℍ} (hτ : 1 / 2 ≤ τ.im)
    (hD : DenomLowerBound c τ z) :
    ‖H2 τ z‖ ≤ (400 ^ 2 * 800 * 2 ^ 40) / c ∧
      ‖H2 τ z‖ ≤ (400 ^ 2 * 800 * 2 ^ 40) / c * Real.exp (2 * π * τ.im) *
        Real.exp (-2 * π * z.im) := by
  have key := H2_norm_mul_den hc hτ hD
  set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40
  have hH := norm_nonneg (H2 τ z)
  have ea := Real.exp_pos (2 * π * τ.im)
  have eb := Real.exp_pos (2 * π * z.im)
  have e1 : Real.exp (2 * π * z.im) * Real.exp (-2 * π * z.im) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · rw [le_div_iff₀ hc]
    have : ‖H2 τ z‖ * c * Real.exp (2 * π * τ.im) ≤ M * Real.exp (2 * π * τ.im) := by
      nlinarith [mul_nonneg (mul_nonneg hH hc.le) eb.le]
    exact le_of_mul_le_mul_right this ea
  · have h2 : ‖H2 τ z‖ * c * Real.exp (2 * π * z.im) ≤ M * Real.exp (2 * π * τ.im) := by
      nlinarith [mul_nonneg (mul_nonneg hH hc.le) ea.le]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    calc ‖H2 τ z‖ * c = ‖H2 τ z‖ * c * Real.exp (2 * π * z.im) * Real.exp (-2 * π * z.im) := by
          rw [mul_assoc (‖H2 τ z‖ * c), e1, mul_one]
      _ ≤ M * Real.exp (2 * π * τ.im) * Real.exp (-2 * π * z.im) := by gcongr

private lemma PS_le_of_den {CI c : ℝ} (hc : 0 < c) (hCI : 0 < CI)
    (hpsiI : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖psiI z‖ ≤ CI * Real.exp (-π * z.im))
    {τ z : ℍ} (hτ : 1 / 2 ≤ τ.im) (hz : 1 / 2 ≤ z.im) (hD : DenomLowerBound c τ z) :
    ‖PS τ z‖ ≤ (16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) / c ∧
      ‖PS τ z‖ ≤ (16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) / c *
        Real.exp (π * τ.im) * Real.exp (-π * z.im) := by
  have key := PS_bound_full hc hCI hpsiI hτ hz hD
  set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)
  have hN : 0 < N := by positivity
  have hP := norm_nonneg (PS τ z)
  set x := Real.exp (-π * τ.im)
  set y := Real.exp (-π * z.im)
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have ex : Real.exp (-2 * π * τ.im) = x ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have ey : Real.exp (-2 * π * z.im) = y ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [ex, ey] at key
  have exi : Real.exp (π * τ.im) * x = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · rw [le_div_iff₀ hc]
    -- `xy ≤ x² + y²`
    have hxy : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hpos : 0 < x * y := mul_pos hx hy
    have : ‖PS τ z‖ * c * (x * y) ≤ N * (x * y) := by
      calc ‖PS τ z‖ * c * (x * y) ≤ ‖PS τ z‖ * (c * (x ^ 2 + y ^ 2)) := by
            rw [mul_assoc]; gcongr
        _ ≤ N * x * y := key
        _ = N * (x * y) := by ring
    exact le_of_mul_le_mul_right this hpos
  · have h2 : ‖PS τ z‖ * c * x ^ 2 ≤ N * x * y := by
      nlinarith [mul_nonneg (mul_nonneg hP hc.le) (sq_nonneg y)]
    have h3 : ‖PS τ z‖ * c * x ≤ N * y := by
      have : ‖PS τ z‖ * c * x * x ≤ N * y * x := by nlinarith
      exact le_of_mul_le_mul_right this hx
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    calc ‖PS τ z‖ * c = Real.exp (π * τ.im) * (‖PS τ z‖ * c * x) := by
          rw [show Real.exp (π * τ.im) * (‖PS τ z‖ * c * x) =
            ‖PS τ z‖ * c * (Real.exp (π * τ.im) * x) by ring, exi, mul_one]
      _ ≤ Real.exp (π * τ.im) * (N * y) := by gcongr
      _ = N * Real.exp (π * τ.im) * y := by ring

/-- Uniform-in-height kernel bounds on the plain strip contour (rays on `Re = 0` from height `1`,
and the `S`-image of the unit line). -/
private def StripKer.UnifBd (k : StripKer) : Prop :=
  ∀ {a b : ℝ}, 0 < a → b < 1 → ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b →
    11 / 10 ≤ τ.im →
    (∀ (t : ℝ) (ht : 0 < t), 1 < t → ‖k.K τ (imPt t ht)‖ ≤ C ∧
      (τ.im ≤ t → ‖k.K τ (imPt t ht)‖ ≤ C * Real.exp (π * τ.im) * Real.exp (-π * t))) ∧
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ‖k.K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C

private lemma h2StripKer_unifBd : h2StripKer.UnifBd := by
  intro a b ha hb
  obtain ⟨c₁, hc₁, hD₁⟩ := exists_denom_ray ha hb
  obtain ⟨c₂, hc₂, hD₂⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := boxSet (-1) 1 1 1) (by norm_num) (isCompact_boxSet one_pos)
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ _ _ hy z hz γ =>
      orbit_disjoint_of_im_between_hi hy (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]) γ)
  set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40
  refine ⟨M / c₁ + M / c₂, by positivity, fun τ h1 h2 h3 => ⟨fun t ht ht1 => ?_, ?_⟩⟩
  · have hb := H2_le_of_den hc₁ (by linarith) (hD₁ τ h1 h2 h3 t ht ht1)
    simp only [imPt_im] at hb
    change ‖H2 τ (imPt t ht)‖ ≤ _ ∧ (_ → ‖H2 τ (imPt t ht)‖ ≤ _)
    have hM2 : 0 ≤ M / c₂ := by positivity
    refine ⟨hb.1.trans (by linarith), fun hle => hb.2.trans ?_⟩
    have e : Real.exp (2 * π * τ.im) * Real.exp (-2 * π * t) ≤
        Real.exp (π * τ.im) * Real.exp (-π * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc M / c₁ * Real.exp (2 * π * τ.im) * Real.exp (-2 * π * t)
        = M / c₁ * (Real.exp (2 * π * τ.im) * Real.exp (-2 * π * t)) := by ring
      _ ≤ (M / c₁ + M / c₂) * (Real.exp (π * τ.im) * Real.exp (-π * t)) := by
          gcongr; linarith
      _ = _ := by ring
  · intro x hx1 hx2
    change ‖H2 τ _‖ ≤ _
    rw [H2_z_S_smul, ofComplex_line one_pos]
    set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
    have hzre : z.re = x := by
      change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
    have hzim : z.im = 1 := by
      change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
    have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
    have hb := (H2_le_of_den hc₂ (by linarith) (hD₂ τ h1 h2 h3 z hz)).1
    have hM1 : 0 ≤ M / c₁ := by positivity
    linarith

private lemma psStripKer_unifBd : psStripKer.UnifBd := by
  intro a b ha hb
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨c₁, hc₁, hD₁⟩ := exists_denom_ray ha hb
  have hSim : ∀ z ∈ boxSet (-1) 1 1 1, 1 / 2 ≤ (ModularGroup.S • z).im := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have hzim : z.im = 1 := le_antisymm h4 h3
    rw [← UpperHalfPlane.coe_im, coe_S_smul, (neg_inv_re_im _).2, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re, hzim]
    have : z.re ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨c₂, hc₂, hD₂⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := (fun z : ℍ => ModularGroup.S • z) '' boxSet (-1) 1 1 1) (by norm_num)
    ((isCompact_boxSet one_pos).image continuous_S_smul')
    (fun z ⟨w, hw, hwz⟩ => hwz ▸ hSim w hw)
    (fun τ _ _ hy z ⟨w, hw, hwz⟩ γ => hwz ▸
      S_line_one_orbit_disjoint hy (le_antisymm hw.2.2.2 hw.2.2.1) γ)
  set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) with hNdef
  have hN : 0 < N := by positivity
  refine ⟨N / c₁ + N / c₂, by positivity, fun τ h1 h2 h3 => ⟨fun t ht ht1 => ?_, ?_⟩⟩
  · have hb := PS_le_of_den hc₁ hCI hpsiI (by linarith) (by simp; linarith)
      (hD₁ τ h1 h2 h3 t ht ht1)
    simp only [imPt_im] at hb
    rw [← hNdef] at hb
    change ‖PS τ (imPt t ht)‖ ≤ _ ∧ (_ → ‖PS τ (imPt t ht)‖ ≤ _)
    have hN2 : 0 ≤ N / c₂ := by positivity
    refine ⟨hb.1.trans (by linarith), fun _ => hb.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN2)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  · intro x hx1 hx2
    change ‖PS τ _‖ ≤ _
    rw [ofComplex_line one_pos]
    set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
    have hzre : z.re = x := by
      change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
    have hzim : z.im = 1 := by
      change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
    have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
    have hb := (PS_le_of_den hc₂ hCI hpsiI (by linarith) (hSim z hz)
      (hD₂ τ h1 h2 h3 _ ⟨z, hz, rfl⟩)).1
    rw [← hNdef] at hb
    have hN1 : 0 ≤ N / c₁ := by positivity
    linarith

private lemma H2_line_unif (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖H2 τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := boxSet (-1) 1 1 1) (by norm_num) (isCompact_boxSet one_pos)
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ _ _ hy z hz γ =>
      orbit_disjoint_of_im_between_hi hy (by linarith [hz.2.2.1]) (by linarith [hz.2.2.2]) γ)
  refine ⟨(400 ^ 2 * 800 * 2 ^ 40) / c, by positivity, fun τ h1 h2 h3 x hx1 hx2 => ?_⟩
  rw [H2_z_S_smul, ofComplex_line one_pos]
  set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hzre : z.re = x := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
  have hzim : z.im = 1 := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
  have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
  exact (H2_le_of_den hc (by linarith) (hD τ h1 h2 h3 z hz)).1

private lemma PS_line_unif (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, a ≤ τ.re → τ.re ≤ b → 11 / 10 ≤ τ.im →
      ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        ‖PS τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C := by
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  have hSim : ∀ z ∈ boxSet (-1) 1 1 1, 1 / 2 ≤ (ModularGroup.S • z).im := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have hzim : z.im = 1 := le_antisymm h4 h3
    rw [← UpperHalfPlane.coe_im, coe_S_smul, (neg_inv_re_im _).2, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re, hzim]
    have : z.re ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨c, hc, hD⟩ := exists_denom_bounds_compact_z (a₁ := a) (b₁ := b) (y₁ := 11 / 10)
    (K_z := (fun z : ℍ => ModularGroup.S • z) '' boxSet (-1) 1 1 1) (by norm_num)
    ((isCompact_boxSet one_pos).image continuous_S_smul')
    (fun z ⟨w, hw, hwz⟩ => hwz ▸ hSim w hw)
    (fun τ _ _ hy z ⟨w, hw, hwz⟩ γ => hwz ▸
      S_line_one_orbit_disjoint hy (le_antisymm hw.2.2.2 hw.2.2.1) γ)
  refine ⟨(16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36)) / c,
    by positivity, fun τ h1 h2 h3 x hx1 hx2 => ?_⟩
  rw [ofComplex_line one_pos]
  set z : ℍ := ⟨(x : ℂ) + ((1 : ℝ) : ℂ) * I, by simp⟩
  have hzre : z.re = x := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).re = x; simp
  have hzim : z.im = 1 := by
    change ((x : ℂ) + ((1 : ℝ) : ℂ) * I).im = 1; simp
  have hz : z ∈ boxSet (-1) 1 1 1 := ⟨hzre ▸ hx1, hzre ▸ hx2, hzim.ge, hzim.le⟩
  exact (PS_le_of_den hc hCI hpsiI (by linarith) (hSim z hz) (hD τ h1 h2 h3 _ ⟨z, hz, rfl⟩)).1

/-- Height-uniform denominator bounds near the axis, on the left-detoured contour: the base
segment, the line `Re z = -1/3`, and everything at least `M₀` above `τ`. -/
private lemma exists_denom_detour_unif :
    ∃ M₀ c : ℝ, 1 ≤ M₀ ∧ 0 < c ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im → ∀ z : ℍ,
      (z ∈ boxSet (-1 / 3) 0 1 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ τ.im + M₀ ≤ z.im) →
        DenomLowerBound c τ z := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_denom_bounds_compact_z (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (K_z := boxSet (-1 / 3) 0 1 1)
    (by norm_num) (isCompact_boxSet one_pos)
    (fun z hz => by linarith [hz.2.2.1])
    (fun τ ha hb hy z hz γ => hi_detour_orbit_disjoint (abs_le.mpr ⟨by linarith, hb⟩) hy
      (Ytop := τ.im + 1) (by linarith) z (Or.inl (le_antisymm hz.2.2.2 hz.2.2.1)) γ)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_denom_bounds_on_strips (a₁ := -2 / 25) (b₁ := 2 / 25)
    (y₁ := 11 / 10) (a₂ := -1 / 3) (b₂ := -1 / 3) (y₂ := 1) (δ₀ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 γ => hi_detour_orbit_disjoint
      (abs_le.mpr ⟨by linarith, hb1⟩) hy1 (Ytop := τ.im + 1) (by linarith) z
      (Or.inr (Or.inl ⟨le_antisymm hb2 ha2, hy2⟩)) γ)
    (fun τ z ha1 hb1 hy1 ha2 hb2 hy2 m => by
      have hz : z.re = -1 / 3 := le_antisymm hb2 ha2
      rw [hz]
      rcases le_or_gt 0 m with hm | hm
      · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
        rw [abs_of_neg (by linarith)]; linarith
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨M₀, c₃, hM₀, hc₃, h₃⟩ := exists_denom_bounds_high_z
  refine ⟨M₀, min c₁ (min c₂ c₃), hM₀, lt_min hc₁ (lt_min hc₂ hc₃),
    fun τ hre h1 z hz => ?_⟩
  obtain ⟨ha, hb⟩ := abs_le.mp hre
  rcases hz with hz | ⟨e1, e2⟩ | hz
  · exact (h₁ τ (by linarith) hb h1 z hz).mono (min_le_left _ _)
  · exact (h₂ τ z (by linarith) hb h1 e1.ge e1.le e2).mono
      ((min_le_right _ _).trans (min_le_left _ _))
  · exact (h₃ τ z (by linarith) hz).mono ((min_le_right _ _).trans (min_le_right _ _))

/-- Height-uniform kernel bounds near the axis, on the left-detoured contour. -/
private def StripKer.DetourUnif (k : StripKer) : Prop :=
  ∃ M₀ C : ℝ, 1 ≤ M₀ ∧ 0 < C ∧ ∀ τ : ℍ, |τ.re| ≤ 2 / 25 → 11 / 10 ≤ τ.im →
    (∀ z : ℍ, (z ∈ boxSet (-1 / 3) 0 1 1 ∨ (z.re = -1 / 3 ∧ 1 ≤ z.im) ∨ τ.im + M₀ ≤ z.im) →
      ‖k.K τ z‖ ≤ C ∧
        (τ.im ≤ z.im → ‖k.K τ z‖ ≤ C * Real.exp (π * τ.im) * Real.exp (-π * z.im))) ∧
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      ‖k.K τ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I))‖ ≤ C

private lemma h2StripKer_detourUnif : h2StripKer.DetourUnif := by
  obtain ⟨M₀, c, hM₀, hc, hD⟩ := exists_denom_detour_unif
  obtain ⟨CL, hCL, hL⟩ := H2_line_unif (-(2 / 25)) (2 / 25)
  set M : ℝ := 400 ^ 2 * 800 * 2 ^ 40 with hMdef
  have hMc : 0 ≤ M / c := by positivity
  refine ⟨M₀, M / c + CL, hM₀, by positivity, fun τ hre h1 => ⟨fun z hz => ?_,
    fun x hx1 hx2 => (hL τ (abs_le.mp hre).1 (abs_le.mp hre).2 h1 x hx1 hx2).trans
      (by linarith)⟩⟩
  have hb := H2_le_of_den hc (by linarith) (hD τ hre h1 z hz)
  rw [← hMdef] at hb
  change ‖H2 τ z‖ ≤ _ ∧ (_ → ‖H2 τ z‖ ≤ _)
  refine ⟨hb.1.trans (by linarith), fun hle => hb.2.trans ?_⟩
  have e : Real.exp (2 * π * τ.im) * Real.exp (-2 * π * z.im) ≤
      Real.exp (π * τ.im) * Real.exp (-π * z.im) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  calc M / c * Real.exp (2 * π * τ.im) * Real.exp (-2 * π * z.im)
      = M / c * (Real.exp (2 * π * τ.im) * Real.exp (-2 * π * z.im)) := by ring
    _ ≤ (M / c + CL) * (Real.exp (π * τ.im) * Real.exp (-π * z.im)) := by
        gcongr; linarith
    _ = _ := by ring

private lemma psStripKer_detourUnif : psStripKer.DetourUnif := by
  obtain ⟨CI, hCI, hpsiI⟩ := exists_bound_psiI_of_half_le
  obtain ⟨M₀, c, hM₀, hc, hD⟩ := exists_denom_detour_unif
  obtain ⟨CL, hCL, hL⟩ := PS_line_unif (-(2 / 25)) (2 / 25)
  set N : ℝ := 16 * 81 * (CI * (2 : ℝ) ^ 36 + 2 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 36) with hNdef
  have hNc : 0 ≤ N / c := by positivity
  refine ⟨M₀, N / c + CL, hM₀, by positivity, fun τ hre h1 => ⟨fun z hz => ?_,
    fun x hx1 hx2 => (hL τ (abs_le.mp hre).1 (abs_le.mp hre).2 h1 x hx1 hx2).trans
      (by linarith)⟩⟩
  have hz2 : 1 / 2 ≤ z.im := by
    rcases hz with hz | ⟨-, hz⟩ | hz
    · linarith [hz.2.2.1]
    · linarith
    · linarith
  have hb := PS_le_of_den hc hCI hpsiI (by linarith) hz2 (hD τ hre h1 z hz)
  rw [← hNdef] at hb
  change ‖PS τ z‖ ≤ _ ∧ (_ → ‖PS τ z‖ ≤ _)
  refine ⟨hb.1.trans (by linarith), fun _ => hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hCL.le) (Real.exp_pos _).le) (Real.exp_pos _).le

/-! #### Polynomial seminorm bounds for the strip families -/

private lemma StripKer.hiT_seminorm_poly (k : StripKer) (hk : k.UnifBd) (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ τ : ℂ, 11 / 10 ≤ τ.im → 1 / 25 ≤ τ.re → τ.re ≤ 24 / 25 →
      SchwartzMap.seminorm ℝ p q (k.hiT s τ) ≤ A * (1 + τ.im) ^ N := by
  obtain ⟨C, hC, hK⟩ := hk (a := 1 / 25) (b := 24 / 25) (by norm_num) (by norm_num)
  obtain ⟨As, Ns, hAs, hseg⟩ := exists_segK_poly p q
  obtain ⟨At, hAt, htail⟩ := exists_tailK_bound p q
  set C' : ℝ := max C (2 * ‖k.c‖ * C)
  have hC' : 0 ≤ C' := le_max_of_le_left hC.le
  refine ⟨As * 4 ^ Ns * C' + C * At, Ns, by positivity, fun τ him hre1 hre2 => ?_⟩
  have hpos : 0 < τ.im := by linarith
  set τ' : ℍ := ofComplex τ
  have hτre : τ'.re = τ.re := (ofComplex_re_im hpos).1
  have hτim : τ'.im = τ.im := (ofComplex_re_im hpos).2
  have him' : 11 / 10 ≤ τ'.im := hτim ▸ him
  obtain ⟨hray, hline⟩ := hK τ' (hτre ▸ hre1) (hτre ▸ hre2) him'
  set T : ℝ := 4 * τ.im
  have hT1 : 1 ≤ T := by simp only [T]; linarith
  have hre := strip_re_ne_int (τ := τ') (by rw [hτre]; linarith) (by rw [hτre]; linarith)
  have hmin : min (1 : ℝ)⁻¹ 1 = 1 := by norm_num
  have hCt : 0 ≤ C * Real.exp (π * τ.im) := by positivity
  obtain ⟨f, hf, -, hsem⟩ := exists_schwartzMap_TrectSplit s (Y := 1) (T := T)
    (C := C') (Ct := C * Real.exp (π * τ.im)) one_pos (by rw [inv_one]; exact hT1) hT1 hC' hCt
    (φ := k.K τ') (g3 := k.g3 τ')
    (by rw [hmin]; exact k.aestronglyMeasurable_ray him' hre)
    (fun u hu => by
      rw [hmin] at hu
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu.1
      rw [ofComplex_I_mul hu0]
      exact ((hray u hu0 hu.1).1).trans (le_max_left _ _))
    (fun u hu => by
      have hu1 : (1 : ℝ) < u := lt_of_le_of_lt hT1 hu
      have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
      rw [ofComplex_I_mul hu0]
      have := (hray u hu0 hu1).2 (by rw [hτim]; simp only [T] at hu; linarith [Set.mem_Ioi.mp hu])
      rwa [hτim] at this)
    (k.aestronglyMeasurable_g3_line_one him')
    (fun x hx => (k.norm_g3_line_le hx.1 hx.2 (hline x hx.1 hx.2)).trans (le_max_right _ _))
  have hext : k.hiT s τ = f := by
    ext x
    rw [k.hiT_apply s ⟨him, by linarith, by linarith⟩ x, hf x]
  rw [hext]
  refine (hsem p q).trans ?_
  have hs := (hseg T hT1).2
  have ht := (htail T hT1).2
  have hX : (1 + T) ^ Ns ≤ 4 ^ Ns * (1 + τ.im) ^ Ns := by
    rw [← mul_pow]; gcongr; simp only [T]; linarith
  have he : Real.exp (π / 4 * T) = Real.exp (π * τ.im) := by
    congr 1; simp only [T]; ring
  have hXN : 1 ≤ (1 + τ.im) ^ Ns := one_le_pow₀ (by linarith)
  calc trectSplitSegK 1 T p q * C' + trectSplitTailK T p q * (C * Real.exp (π * τ.im))
      = trectSplitSegK 1 T p q * C' + C * (trectSplitTailK T p q * Real.exp (π / 4 * T)) := by
        rw [he]; ring
    _ ≤ As * (1 + T) ^ Ns * C' + C * At := by gcongr
    _ ≤ As * (4 ^ Ns * (1 + τ.im) ^ Ns) * C' + C * At * (1 + τ.im) ^ Ns := by
        have := le_mul_of_one_le_right (mul_nonneg hC.le hAt) hXN
        gcongr
    _ = (As * 4 ^ Ns * C' + C * At) * (1 + τ.im) ^ Ns := by ring

private lemma StripKer.hiTD_seminorm_poly (k : StripKer) (hk : k.DetourBd) (hu : k.DetourUnif)
    (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ τ : ℂ, 11 / 10 < τ.im → |τ.re| ≤ 1 / 25 →
      SchwartzMap.seminorm ℝ p q (k.hiTD hk s τ) ≤ A * (1 + τ.im) ^ N := by
  obtain ⟨M₀, C, hM₀, hC, hK⟩ := hu
  obtain ⟨As, Ns, hAs, hseg⟩ := exists_segK_poly p q
  obtain ⟨At, hAt, htail⟩ := exists_tailK_bound p q
  set C' : ℝ := max C (2 * ‖k.c‖ * C)
  have hC' : 0 ≤ C' := le_max_of_le_left hC.le
  refine ⟨As * (4 + 4 * M₀) ^ Ns * C' + C * Real.exp (-(π * M₀)) * At, Ns, by positivity,
    fun τ him hre => ?_⟩
  have hpos : 0 < τ.im := by linarith
  set τ' : ℍ := ofComplex τ
  have hτre : τ'.re = τ.re := (ofComplex_re_im hpos).1
  have hτim : τ'.im = τ.im := (ofComplex_re_im hpos).2
  have hre' : |τ'.re| ≤ 2 / 25 := by rw [hτre]; linarith
  have him' : 11 / 10 ≤ τ'.im := by rw [hτim]; linarith
  set R : ℝ := 4 * τ.im + 4 * M₀ - 1
  have hR : 2 ≤ R := by simp only [R]; linarith
  have hRτ : τ.im < R := by simp only [R]; linarith
  obtain ⟨Cd, -, hdd⟩ := k.detour_data hk hR
  obtain ⟨m1, -, m2, -, m3, -, m4, -, m5, -⟩ := hdd τ' hre' him' (by rw [hτim]; exact hRτ.le)
  obtain ⟨hKz, hline⟩ := hK τ' hre' him'
  have hYtop : 1 < R + 1 := by linarith
  have hhigh : τ'.im + M₀ ≤ R + 1 := by rw [hτim]; simp only [R]; linarith
  have hCt : 0 ≤ C * Real.exp (π * τ.im) := by positivity
  obtain ⟨f, hf, -, hsem⟩ := exists_schwartzMap_TrectDetourBoth_bd s (Ytop := R + 1)
    (C := C') (Ct := C * Real.exp (π * τ.im)) hYtop hC' hCt (φ := k.K τ') (g3 := k.g3 τ')
    m1
    (fun x hx => by
      rw [ofComplex_add_I]
      refine ((hKz _ (Or.inl ?_)).1).trans (le_max_left _ _)
      exact ⟨by simp; linarith [hx.1], by simpa using hx.2, by simp, by simp⟩)
    m2
    (fun y hy => by
      have hy1 : 1 < y := hy.1
      rw [ofComplex_left_third (by linarith)]
      refine ((hKz _ (Or.inr (Or.inl ⟨by simp, by simp; linarith⟩))).1).trans (le_max_left _ _))
    m3
    (fun x hx => by
      have hp : 0 < ((x : ℂ) + ((R + 1 : ℝ) : ℂ) * I).im := by simp; linarith
      rw [show ofComplex ((x : ℂ) + ((R + 1 : ℝ) : ℂ) * I) =
          ⟨(x : ℂ) + ((R + 1 : ℝ) : ℂ) * I, hp⟩ from
        UpperHalfPlane.ext (by rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp])]
      refine ((hKz _ (Or.inr (Or.inr ?_))).1).trans (le_max_left _ _)
      change τ'.im + M₀ ≤ ((x : ℂ) + ((R + 1 : ℝ) : ℂ) * I).im
      simpa using hhigh)
    m4
    (fun u hu' => by
      have hu1 : R + 1 < u := hu'
      have hu0 : (0 : ℝ) < u := by linarith
      rw [ofComplex_I_mul hu0]
      have h := (hKz (imPt u hu0) (Or.inr (Or.inr (by simp only [imPt_im]; linarith)))).2
        (by simp only [imPt_im]; rw [hτim]; linarith)
      simp only [imPt_im] at h
      rwa [hτim] at h)
    m5
    (fun x hx => by
      have h := k.norm_g3_line_le hx.1 hx.2 (hline x hx.1 hx.2)
      simp only [Complex.ofReal_one, one_mul] at h
      exact h.trans (le_max_right _ _))
  have hext : k.hiTD hk s τ = f := by
    rw [k.hiTD_eq_detT hk s hR (by linarith) him hRτ]
    ext x
    rw [k.detT_apply hk s ⟨hR, by linarith, him.le, hRτ.le⟩ x, hf x]
  rw [hext]
  refine (hsem p q).trans ?_
  have hT1 : 1 ≤ R + 1 := hYtop.le
  have hs := (hseg (R + 1) hT1).1
  have ht := (htail (R + 1) hT1).1
  have hX : (1 + (R + 1)) ^ Ns ≤ (4 + 4 * M₀) ^ Ns * (1 + τ.im) ^ Ns := by
    rw [← mul_pow]; gcongr; simp only [R]; nlinarith
  have he : Real.exp (π * τ.im) = Real.exp (-(π * M₀)) * Real.exp (π / 4 * (R + 1)) := by
    rw [← Real.exp_add]; congr 1; simp only [R]; ring
  have hXN : 1 ≤ (1 + τ.im) ^ Ns := one_le_pow₀ (by linarith)
  have hE : 0 ≤ C * Real.exp (-(π * M₀)) := by positivity
  calc trectDBSegK (R + 1) p q * C' + trectDBTailK (R + 1) p q * (C * Real.exp (π * τ.im))
      = trectDBSegK (R + 1) p q * C' + C * Real.exp (-(π * M₀)) *
          (trectDBTailK (R + 1) p q * Real.exp (π / 4 * (R + 1))) := by
        rw [he]; ring
    _ ≤ As * (1 + (R + 1)) ^ Ns * C' + C * Real.exp (-(π * M₀)) * At := by gcongr
    _ ≤ As * ((4 + 4 * M₀) ^ Ns * (1 + τ.im) ^ Ns) * C' +
          C * Real.exp (-(π * M₀)) * At * (1 + τ.im) ^ Ns := by
        have := le_mul_of_one_le_right (mul_nonneg hE hAt) hXN
        gcongr
    _ = (As * (4 + 4 * M₀) ^ Ns * C' + C * Real.exp (-(π * M₀)) * At) * (1 + τ.im) ^ Ns := by
        ring

private lemma StripKer.hiW_seminorm_poly (k : StripKer) (hk : k.DetourBd) (hu : k.DetourUnif)
    (hb : k.UnifBd) (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ τ : ℂ, 11 / 10 < τ.im → -1 / 25 ≤ τ.re → τ.re ≤ 24 / 25 →
      SchwartzMap.seminorm ℝ p q (k.hiW hk s τ) ≤ A * (1 + τ.im) ^ N := by
  obtain ⟨A₁, N₁, hA₁, h₁⟩ := k.hiT_seminorm_poly hb s p q
  obtain ⟨A₂, N₂, hA₂, h₂⟩ := k.hiTD_seminorm_poly hk hu s p q
  refine ⟨A₁ + A₂, N₁ + N₂, by positivity, fun τ him hre1 hre2 => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + τ.im := by linarith
  have e₁ : (1 + τ.im) ^ N₁ ≤ (1 + τ.im) ^ (N₁ + N₂) := pow_le_pow_right₀ hX (by omega)
  have e₂ : (1 + τ.im) ^ N₂ ≤ (1 + τ.im) ^ (N₁ + N₂) := pow_le_pow_right₀ hX (by omega)
  have hXN : 0 ≤ (1 + τ.im) ^ (N₁ + N₂) := by positivity
  have hT : 1 / 25 ≤ τ.re → SchwartzMap.seminorm ℝ p q (k.hiT s τ) ≤
      (A₁ + A₂) * (1 + τ.im) ^ (N₁ + N₂) := fun hre => by
    calc _ ≤ A₁ * (1 + τ.im) ^ N₁ := h₁ τ him.le hre hre2
      _ ≤ A₁ * (1 + τ.im) ^ (N₁ + N₂) := by gcongr
      _ ≤ _ := by nlinarith
  unfold StripKer.hiW
  split_ifs with h
  · by_cases hre : τ.re ≤ 1 / 25
    · calc _ ≤ A₂ * (1 + τ.im) ^ N₂ := h₂ τ him (abs_le.mpr ⟨by linarith, hre⟩)
        _ ≤ A₂ * (1 + τ.im) ^ (N₁ + N₂) := by gcongr
        _ ≤ _ := by nlinarith
    · push Not at hre
      rw [k.hiTD_eq_hiT hk s (by linarith) (abs_lt.mp h).2 him]
      exact hT hre.le
  · push Not at h
    exact hT (by rcases le_abs'.mp h with h' | h' <;> linarith)

end U2BaseBound

/-! ### Section 5M: the `U₂` base bound and the uniform small-height bound

`hbase` for the `U₂` component of the cocycle 3-vector, in three regions of
`{|Re τ| ≤ 1/2, Im τ > 7/10}`: the upper strip `-1/25 ≤ Re ≤ 1/2` (strip formula `u2GW`), the left
edge `Re < -1/25` (the `T`-law of the 3-vector, solved for `U₂(τ)`), and the band
`Im ≤ 11/10` (`U₂ = τ⁻⁴ F(S•τ + 1)` on `Ω_S`). With the `F`-components (Section 5K) this gives
`hbase` and hence the uniform small-height bound. -/

section U2Hbase

open scoped Matrix

/-- Seminorms of the complex Gaussian `e(z)`, polynomial in `‖z‖` and `(Im z)⁻¹`. -/
private lemma exists_eC_seminorm_bound (k q : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ z : ℂ, 0 < z.im →
      SchwartzMap.seminorm ℝ k q (eC z) ≤ C * (1 + ‖z‖) ^ d * (1 + z.im⁻¹) ^ d := by
  obtain ⟨C, d, hC, h⟩ := exists_gaussianComplex_poly_bound k q
  refine ⟨C, d, hC, fun z hz => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℝ k q _ (by positivity) fun x => ?_
  have hfun : (eC z : E8 → ℂ) = fun y => cexp (π * I * z * ((‖y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y; exact eC_apply hz y
  rw [hfun]; exact h z hz x

private lemma norm_le_one_add_im {τ : ℂ} (h0 : 0 ≤ τ.im) (hre : |τ.re| ≤ 1) :
    ‖τ‖ ≤ 1 + τ.im := by
  have := Complex.norm_le_abs_re_add_abs_im τ
  rw [abs_of_nonneg h0] at this; linarith

private lemma im_le_norm' (τ : ℂ) : τ.im ≤ ‖τ‖ :=
  (le_abs_self _).trans (Complex.abs_im_le_norm τ)

/-- The points `-τ⁻¹ + c` (`c` real, `|c| ≤ 1`) for `Im τ ≥ 1`. -/
private lemma negInv_add_est {τ : ℂ} (him : 1 ≤ τ.im) {c : ℂ} (hc : c.im = 0) (hcn : ‖c‖ ≤ 1) :
    0 < (-τ⁻¹ + c).im ∧ ‖-τ⁻¹ + c‖ ≤ 2 ∧ (-τ⁻¹ + c).im⁻¹ ≤ ‖τ‖ ^ 2 := by
  have hn : 1 ≤ ‖τ‖ := him.trans (im_le_norm' τ)
  have hn0 : 0 < ‖τ‖ := by linarith
  have him' : (-τ⁻¹ + c).im = τ.im / ‖τ‖ ^ 2 := by
    simp [Complex.inv_im, hc, Complex.normSq_eq_norm_sq, neg_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [him']; exact div_pos (by linarith) (by positivity)
  · calc ‖-τ⁻¹ + c‖ ≤ ‖τ⁻¹‖ + ‖c‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_neg]
      _ ≤ 1 + 1 := by
          gcongr; rw [norm_inv]; exact inv_le_one_of_one_le₀ hn
      _ = 2 := by norm_num
  · rw [him', inv_div]; exact div_le_self (sq_nonneg _) him

private lemma norm_two_I_div_pi_le : ‖(2 * I / π : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
    mul_one, div_le_one pi_pos]
  norm_num; linarith [Real.two_le_pi]

private lemma norm_pi_I_le : ‖(π * I : ℂ)‖ ≤ 4 := by
  rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, mul_one]
  linarith [Real.pi_le_four]

private lemma norm_sign (s : Sector) : ‖s.sign‖ = 1 := by cases s <;> simp [Sector.sign]

private lemma le_poly_mono {A A' P X y : ℝ} {N N' : ℕ} (hX : 1 ≤ X) (hP : 0 ≤ P) (hA0 : 0 ≤ A)
    (hA : A ≤ A') (hN : N ≤ N') (hy : y ≤ A * P * X ^ N) : y ≤ A' * P * X ^ N' := by
  refine hy.trans ?_
  have h1 : X ^ N ≤ X ^ N' := pow_le_pow_right₀ hX hN
  have h2 : 0 ≤ X ^ N := by positivity
  calc A * P * X ^ N ≤ A' * P * X ^ N := by gcongr
    _ ≤ A' * P * X ^ N' := by gcongr; nlinarith

/-- Step 1: seminorms of the continued operator family `U₂T` grow polynomially in `Im τ`. -/
private lemma Sector.exists_u2TW_seminorm_poly (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ τ : ℂ, 11 / 10 < τ.im → -1 / 25 ≤ τ.re → τ.re ≤ 24 / 25 →
      SchwartzMap.seminorm ℝ p q (s.u2TW τ) ≤ A * (1 + τ.im) ^ N := by
  cases s
  · obtain ⟨A, N, hA, h⟩ := h2StripKer.hiW_seminorm_poly h2StripKer_detourBd
      h2StripKer_detourUnif h2StripKer_unifBd .plus p q
    obtain ⟨MA, hMA, hMA'⟩ := Sector.plus.exists_hiP_seminorm_bound (p := .A) (by decide) p q
    obtain ⟨MB, hMB, hMB'⟩ := Sector.plus.exists_hiP_seminorm_bound (p := .B) (by decide) p q
    refine ⟨MB + MA + A, N + 2, by positivity, fun τ him hre1 hre2 => ?_⟩
    set X := 1 + τ.im with hXdef
    have hX : 1 ≤ X := by linarith
    have hτX : ‖τ‖ ≤ X := norm_le_one_add_im (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hc := norm_two_I_div_pi_le
    have sA := hMA' τ him.le
    have sB := hMB' τ him.le
    have sW := h τ him hre1 hre2
    rw [← hXdef] at sW
    have s0A := apply_nonneg (SchwartzMap.seminorm ℝ p q) (Sector.plus.hiP .A τ)
    have s0B := apply_nonneg (SchwartzMap.seminorm ℝ p q) (Sector.plus.hiP .B τ)
    have s0W := apply_nonneg (SchwartzMap.seminorm ℝ p q)
      (h2StripKer.hiW h2StripKer_detourBd .plus τ)
    simp only [Sector.u2TW]
    refine (map_add_le_add _ _ _).trans ((add_le_add (map_add_le_add _ _ _) le_rfl).trans ?_)
    rw [seminorm_smul_complex, seminorm_smul_complex, seminorm_smul_complex, norm_pow, norm_mul,
      norm_neg]
    have e2 : X ^ 2 ≤ X ^ (N + 2) := pow_le_pow_right₀ hX (by omega)
    have e1 : X ≤ X ^ (N + 2) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (N + 2) := pow_le_pow_right₀ hX (by omega)
    have eN : X ^ N ≤ X ^ (N + 2) := pow_le_pow_right₀ hX (by omega)
    have hτ0 := norm_nonneg τ
    have hc0 := norm_nonneg (2 * I / π : ℂ)
    calc ‖τ‖ ^ 2 * SchwartzMap.seminorm ℝ p q (Sector.plus.hiP .B τ) +
          ‖(2 * I / π : ℂ)‖ * ‖τ‖ * SchwartzMap.seminorm ℝ p q (Sector.plus.hiP .A τ) +
          ‖(2 * I / π : ℂ)‖ * SchwartzMap.seminorm ℝ p q
            (h2StripKer.hiW h2StripKer_detourBd .plus τ)
        ≤ X ^ 2 * MB + 1 * X * MA + 1 * (A * X ^ N) := by gcongr
      _ ≤ X ^ (N + 2) * MB + X ^ (N + 2) * MA + A * X ^ (N + 2) := by
          nlinarith [mul_le_mul_of_nonneg_right e2 hMB, mul_le_mul_of_nonneg_right e1 hMA,
            mul_le_mul_of_nonneg_left eN hA]
      _ = (MB + MA + A) * X ^ (N + 2) := by ring
  · obtain ⟨A, N, hA, h⟩ := psStripKer.hiW_seminorm_poly psStripKer_detourBd
      psStripKer_detourUnif psStripKer_unifBd .minus p q
    refine ⟨A, N, hA, fun τ him hre1 hre2 => ?_⟩
    simp only [Sector.u2TW]
    rw [seminorm_smul_complex]
    have s0W := apply_nonneg (SchwartzMap.seminorm ℝ p q)
      (psStripKer.hiW psStripKer_detourBd .minus τ)
    calc _ ≤ 1 * SchwartzMap.seminorm ℝ p q (psStripKer.hiW psStripKer_detourBd .minus τ) := by
          gcongr; exact norm_two_I_div_pi_le
      _ ≤ A * (1 + τ.im) ^ N := by rw [one_mul]; exact h τ him hre1 hre2

/-- Steps 2-3: seminorms of the strip formula `u2GW` grow polynomially in `Im τ`. -/
private lemma Sector.exists_u2GW_seminorm_poly (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ τ : ℂ, 11 / 10 < τ.im → -1 / 25 ≤ τ.re → τ.re ≤ 24 / 25 →
      SchwartzMap.seminorm ℝ p q (s.u2GW τ) ≤ A * (1 + τ.im) ^ N := by
  obtain ⟨AT, NT, hAT, hT⟩ := s.exists_u2TW_seminorm_poly p q
  obtain ⟨MF, hMF, hF⟩ := s.exists_hiF_seminorm_bound p q
  obtain ⟨C, d, hC, hG⟩ := exists_eC_seminorm_bound p q
  refine ⟨2 * MF + 4 * AT + C * 3 ^ d * 2 ^ d, NT + 2 * d + 1, by positivity,
    fun τ him hre1 hre2 => ?_⟩
  set X := 1 + τ.im with hXdef
  have hX : 1 ≤ X := by linarith
  have hτX : ‖τ‖ ≤ X := norm_le_one_add_im (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hn1 : 1 ≤ ‖τ‖ := by linarith [im_le_norm' τ]
  obtain ⟨hz0, hzn, hzi⟩ := negInv_add_est (τ := τ) (c := 1) (by linarith) (by simp) (by simp)
  have b1 : SchwartzMap.seminorm ℝ p q (s.globF τ) ≤ 2 * MF * X := by
    rw [s.globF_eq_hiF him]
    calc _ ≤ MF * (1 + ‖τ‖) := hF τ him.le
      _ ≤ MF * (2 * X) := by gcongr; linarith
      _ = 2 * MF * X := by ring
  have b2 : SchwartzMap.seminorm ℝ p q (s.u2TW τ) ≤ AT * X ^ NT := hT τ him hre1 hre2
  have b3 : SchwartzMap.seminorm ℝ p q (eC (-τ⁻¹ + 1)) ≤ C * 3 ^ d * 2 ^ d * X ^ (2 * d) := by
    refine (hG _ hz0).trans ?_
    have k1 : (1 + ‖-τ⁻¹ + 1‖) ^ d ≤ 3 ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    have k2 : (1 + (-τ⁻¹ + 1).im⁻¹) ^ d ≤ (2 * X ^ 2) ^ d := by
      refine pow_le_pow_left₀ (by have := inv_nonneg.mpr hz0.le; linarith) ?_ d
      have : ‖τ‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτX 2
      nlinarith
    calc C * (1 + ‖-τ⁻¹ + 1‖) ^ d * (1 + (-τ⁻¹ + 1).im⁻¹) ^ d ≤ C * 3 ^ d * (2 * X ^ 2) ^ d := by
          gcongr
      _ = C * 3 ^ d * 2 ^ d * X ^ (2 * d) := by rw [mul_pow, ← pow_mul]; ring
  have n3 : ‖((τ ^ 4)⁻¹ : ℂ)‖ ≤ 1 := by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
  have s0F := apply_nonneg (SchwartzMap.seminorm ℝ p q) (s.globF τ)
  have s0T := apply_nonneg (SchwartzMap.seminorm ℝ p q) (s.u2TW τ)
  have s0G := apply_nonneg (SchwartzMap.seminorm ℝ p q) (eC (-τ⁻¹ + 1))
  unfold Sector.u2GW
  refine (map_add_le_add _ _ _).trans ((add_le_add (map_add_le_add _ _ _) le_rfl).trans ?_)
  rw [seminorm_smul_complex, seminorm_smul_complex, seminorm_smul_complex, norm_neg, norm_sign,
    one_mul]
  set N := NT + 2 * d + 1
  have e1 : X ≤ X ^ N := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ N := pow_le_pow_right₀ hX (by omega)
  have eT : X ^ NT ≤ X ^ N := pow_le_pow_right₀ hX (by omega)
  have eG : X ^ (2 * d) ≤ X ^ N := pow_le_pow_right₀ hX (by omega)
  calc SchwartzMap.seminorm ℝ p q (s.globF τ) + ‖(π * I : ℂ)‖ * SchwartzMap.seminorm ℝ p q
          (s.u2TW τ) + ‖((τ ^ 4)⁻¹ : ℂ)‖ * SchwartzMap.seminorm ℝ p q (eC (-τ⁻¹ + 1))
      ≤ 2 * MF * X + 4 * (AT * X ^ NT) + 1 * (C * 3 ^ d * 2 ^ d * X ^ (2 * d)) := by
        gcongr; exact norm_pi_I_le
    _ ≤ 2 * MF * X ^ N + 4 * (AT * X ^ N) + 1 * (C * 3 ^ d * 2 ^ d * X ^ N) := by
        gcongr
    _ = (2 * MF + 4 * AT + C * 3 ^ d * 2 ^ d) * X ^ N := by ring

/-- The `U₂` component of the cocycle 3-vector on the upper strip, via `u2GW`. -/
private lemma Sector.exists_cvec_U2_hi_bound (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), 11 / 10 < τ.im →
      -1 / 25 ≤ τ.re → τ.re ≤ 24 / 25 →
      ‖x‖ ^ p * ‖s.cvec q x v τ 2‖ ≤ A * (∏ j, ‖v j‖) * (1 + τ.im) ^ N := by
  obtain ⟨A, N, hA, h⟩ := s.exists_u2GW_seminorm_poly p q
  refine ⟨A, N, hA, fun x v τ him hre1 hre2 => ?_⟩
  have hq : (τ : ℂ) ∈ qReg :=
    ⟨by simp only [UpperHalfPlane.coe_im]; linarith, by simp only [UpperHalfPlane.coe_re]; linarith,
      by simp only [UpperHalfPlane.coe_re]; linarith⟩
  have hw : (τ : ℂ) ∈ wStrip := ⟨by simpa using him, hq.2.1, hq.2.2⟩
  have e : s.cvec q x v τ 2 = evD q x v (s.u2GW τ) := by
    change evD q x v (s.u2 τ) = _
    rw [s.u2_eq_u2Base hq, s.u2Base_eq_u2GW hw]
  rw [e]
  calc _ ≤ SchwartzMap.seminorm ℝ p q (s.u2GW τ) * ∏ j, ‖v j‖ :=
        pow_mul_norm_evD_le_seminorm p q x v _
    _ ≤ A * (1 + τ.im) ^ N * ∏ j, ‖v j‖ := by
        gcongr; exact h τ (by simpa using him) (by simpa using hre1) (by simpa using hre2)
    _ = _ := by ring

end U2Hbase

section U2Hbase2

open scoped Matrix

/-- The row-3 `T`-law of the cocycle 3-vector, as a scalar identity. -/
private lemma Sector.cvec_T_two (s : Sector) (q : ℕ) (x : E8) (v : Fin q → E8) (τ : ℍ) :
    s.cvec q x v ((1 : ℝ) +ᵥ τ) 2 = 2 * s.cvec q x v τ 0 + s.sign * s.cvec q x v τ 2 +
      (-2 * s.sign * s.cErr q x v τ +
        ((τ : ℂ) ^ 4)⁻¹ * s.cErr q x v ((-1 : ℝ) +ᵥ (ModularGroup.S • τ))) := by
  rw [congrFun (s.cvec_T q x v τ) 2]
  simp [dotProduct, Fin.sum_univ_three, matT, cocycleTVec]

/-- Step 4: the `U₂` component on the left edge `-1/2 ≤ Re τ ≤ -1/25` of the upper strip, from the
`T`-law solved for `U₂(τ)` and the bound at `τ + 1`. -/
private lemma Sector.exists_cvec_U2_left_bound (s : Sector) (p q : ℕ) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), 11 / 10 < τ.im →
      -1 / 2 ≤ τ.re → τ.re ≤ -1 / 25 →
      ‖x‖ ^ p * ‖s.cvec q x v τ 2‖ ≤ A * (∏ j, ‖v j‖) * (1 + τ.im) ^ N := by
  obtain ⟨A₁, N₁, hA₁, h₁⟩ := s.exists_cvec_U2_hi_bound p q
  obtain ⟨M, hM, hF⟩ := s.exists_cvec_F_base_bound p q
  obtain ⟨ME, dE, hME, hE⟩ := s.exists_cErr_bound p q
  set K₃ := ME * 2 ^ (2 * dE) * 2 ^ (2 * dE + 4)
  set K₄ := ME * 3 ^ (2 * dE) * 2 ^ (2 * dE + 4)
  set N := N₁ + 6 * dE + 9
  refine ⟨A₁ + 2 * M + 2 * K₃ + K₄, N, by positivity, fun x v τ him hre1 hre2 => ?_⟩
  set P := ∏ j, ‖v j‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => norm_nonneg _
  set X := 1 + τ.im with hXdef
  have hX : 1 ≤ X := by linarith
  have hxp : 0 ≤ ‖x‖ ^ p := by positivity
  have hτX : ‖(τ : ℂ)‖ ≤ X := norm_le_one_add_im (by simp; linarith)
    (abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩)
  -- the four terms
  set L := s.cvec q x v ((1 : ℝ) +ᵥ τ) 2
  set a := s.cvec q x v τ 0
  set c := s.cvec q x v τ 2
  set E₁ := s.cErr q x v τ
  set τ' : ℍ := (-1 : ℝ) +ᵥ (ModularGroup.S • τ)
  set E₂ := s.cErr q x v τ'
  have key := s.cvec_T_two q x v τ
  have hc : c = s.sign * (L - 2 * a - (-2 * s.sign * E₁ + ((τ : ℂ) ^ 4)⁻¹ * E₂)) := by
    linear_combination (-s.sign) * key - c * s.sign_sq
  have hn1 : 1 ≤ ‖(τ : ℂ)‖ := by linarith [im_le_norm' (τ : ℂ), UpperHalfPlane.coe_im τ]
  have n4 : ‖(((τ : ℂ) ^ 4)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hn1)
  have tri : ‖c‖ ≤ ‖L‖ + 2 * ‖a‖ + 2 * ‖E₁‖ + ‖E₂‖ := by
    rw [hc, norm_mul, norm_sign, one_mul]
    have h2a : ‖2 * a‖ = 2 * ‖a‖ := by rw [norm_mul]; norm_num
    have h2E : ‖-2 * s.sign * E₁‖ = 2 * ‖E₁‖ := by rw [norm_mul, norm_mul, norm_sign]; norm_num
    have hE2 : ‖((τ : ℂ) ^ 4)⁻¹ * E₂‖ ≤ ‖E₂‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) n4
    calc _ ≤ ‖L - 2 * a‖ + ‖-2 * s.sign * E₁ + ((τ : ℂ) ^ 4)⁻¹ * E₂‖ := norm_sub_le _ _
      _ ≤ (‖L‖ + ‖2 * a‖) + (‖-2 * s.sign * E₁‖ + ‖((τ : ℂ) ^ 4)⁻¹ * E₂‖) :=
          add_le_add (norm_sub_le _ _) (norm_add_le _ _)
      _ ≤ _ := by rw [h2a, h2E]; linarith
  -- bound each term by `K * P * X ^ N`
  have bL : ‖x‖ ^ p * ‖L‖ ≤ A₁ * P * X ^ N := by
    refine le_poly_mono hX hP hA₁ le_rfl (show N₁ ≤ N₁ + 6 * dE + 9 by omega) ?_
    have := h₁ x v ((1 : ℝ) +ᵥ τ) (by rw [UpperHalfPlane.vadd_im]; exact him)
      (by rw [UpperHalfPlane.vadd_re]; linarith) (by rw [UpperHalfPlane.vadd_re]; linarith)
    rwa [UpperHalfPlane.vadd_im] at this
  have ba : ‖x‖ ^ p * ‖a‖ ≤ M * P * X ^ N := by
    refine le_poly_mono hX hP hM le_rfl (show 1 ≤ N₁ + 6 * dE + 9 by omega) ?_
    rw [pow_one]
    exact (hF x v τ (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).1
  have bE₁ : ‖x‖ ^ p * ‖E₁‖ ≤ K₃ * P * X ^ N := by
    refine le_poly_mono hX hP (by positivity) le_rfl (show 2 * dE ≤ N₁ + 6 * dE + 9 by omega) ?_
    refine (hE x v τ).trans ?_
    have k1 : (1 + ‖(τ : ℂ)‖) ^ (2 * dE) ≤ (2 * X) ^ (2 * dE) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have k2 : (1 + τ.im⁻¹) ^ (2 * dE + 4) ≤ 2 ^ (2 * dE + 4) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : τ.im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    calc ME * P * (1 + ‖(τ : ℂ)‖) ^ (2 * dE) * (1 + τ.im⁻¹) ^ (2 * dE + 4)
        ≤ ME * P * (2 * X) ^ (2 * dE) * 2 ^ (2 * dE + 4) := by gcongr
      _ = K₃ * P * X ^ (2 * dE) := by rw [mul_pow]; ring
  have bE₂ : ‖x‖ ^ p * ‖E₂‖ ≤ K₄ * P * X ^ N := by
    refine le_poly_mono hX hP (by positivity) le_rfl
      (show 2 * (2 * dE + 4) ≤ N₁ + 6 * dE + 9 by omega) ?_
    refine (hE x v τ').trans ?_
    have hτ'c : (τ' : ℂ) = -(τ : ℂ)⁻¹ + (-1 : ℂ) := by
      rw [UpperHalfPlane.coe_vadd, coe_S_smul]; push_cast; ring
    obtain ⟨_, hzn, hzi⟩ := negInv_add_est (τ := (τ : ℂ)) (c := -1) (by simp; linarith)
      (by simp) (by simp)
    rw [← hτ'c] at hzn hzi
    rw [UpperHalfPlane.coe_im] at hzi
    have k1 : (1 + ‖(τ' : ℂ)‖) ^ (2 * dE) ≤ 3 ^ (2 * dE) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have k2 : (1 + τ'.im⁻¹) ^ (2 * dE + 4) ≤ (2 * X ^ 2) ^ (2 * dE + 4) := by
      refine pow_le_pow_left₀ (by have := inv_nonneg.mpr τ'.im_pos.le; linarith) ?_ _
      have : ‖(τ : ℂ)‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτX 2
      nlinarith
    calc ME * P * (1 + ‖(τ' : ℂ)‖) ^ (2 * dE) * (1 + τ'.im⁻¹) ^ (2 * dE + 4)
        ≤ ME * P * 3 ^ (2 * dE) * (2 * X ^ 2) ^ (2 * dE + 4) := by gcongr
      _ = K₄ * P * X ^ (2 * (2 * dE + 4)) := by rw [mul_pow, ← pow_mul]; ring
  calc ‖x‖ ^ p * ‖c‖ ≤ ‖x‖ ^ p * (‖L‖ + 2 * ‖a‖ + 2 * ‖E₁‖ + ‖E₂‖) := by gcongr
    _ = ‖x‖ ^ p * ‖L‖ + 2 * (‖x‖ ^ p * ‖a‖) + 2 * (‖x‖ ^ p * ‖E₁‖) + ‖x‖ ^ p * ‖E₂‖ := by ring
    _ ≤ A₁ * P * X ^ N + 2 * (M * P * X ^ N) + 2 * (K₃ * P * X ^ N) + K₄ * P * X ^ N := by
        gcongr
    _ = (A₁ + 2 * M + 2 * K₃ + K₄) * P * X ^ N := by ring

/-- Step 5: the `U₂` component on the band `7/10 < Im τ ≤ 11/10`, `|Re τ| ≤ 1/2`, where
`U₂(τ) = τ⁻⁴ F(-τ⁻¹ + 1)` (`τ ∈ Ω_S`). -/
private lemma Sector.exists_cvec_U2_band_bound (s : Sector) (p q : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), 7 / 10 < τ.im → τ.im ≤ 11 / 10 →
      |τ.re| ≤ 1 / 2 → ‖x‖ ^ p * ‖s.cvec q x v τ 2‖ ≤ A * ∏ j, ‖v j‖ := by
  obtain ⟨MF, hMF, hF⟩ := s.exists_hiF_seminorm_bound p q
  obtain ⟨M2, hM2, h2⟩ := s.exists_globF_band_seminorm_bound p q
  obtain ⟨MB, hMB, hB⟩ := s.exists_globB_band_seminorm_bound p q
  refine ⟨5 * (4 * MF + M2 + 4 * MB), by positivity, fun x v τ him1 him2 hre => ?_⟩
  set t : ℂ := (τ : ℂ) with htdef
  have hti : t.im = τ.im := UpperHalfPlane.coe_im τ
  have htr : t.re = τ.re := UpperHalfPlane.coe_re τ
  rw [← hti] at him1 him2; rw [← htr] at hre
  have hS : t ∈ omegaS := mem_omegaS_of him1 him2 (hre.trans (by norm_num))
  have hre2 : t.re ^ 2 ≤ 1 / 4 := by
    have := sq_abs t.re; nlinarith [abs_nonneg t.re]
  have hn2 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hpos : 0 < ‖t‖ ^ 2 := by rw [hn2]; nlinarith
  set w : ℂ := -t⁻¹ with hwdef
  have hwim : w.im = t.im / ‖t‖ ^ 2 := by
    simp [w, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div]
  have hwre : w.re = -t.re / ‖t‖ ^ 2 := by
    simp [w, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_div]
  have hw1 : 7 / 10 < w.im := by
    rw [hwim, lt_div_iff₀ hpos, hn2]; nlinarith
  have hwr : |w.re| ≤ 3 / 2 := by
    rw [hwre, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos, hn2]
    have := abs_le.mp hre; rcases le_total 0 t.re with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have htn : 7 / 10 ≤ ‖t‖ := by linarith [im_le_norm' t]
  have hwn : ‖w + 1‖ ≤ 3 := by
    calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 + 1 := by
          gcongr
          · rw [hwdef, norm_neg, norm_inv]
            calc ‖t‖⁻¹ ≤ (7 / 10)⁻¹ := inv_anti₀ (by norm_num) htn
              _ ≤ 2 := by norm_num
          · simp
      _ = 3 := by norm_num
  have hsem : SchwartzMap.seminorm ℝ p q (s.globF (w + 1)) ≤ 4 * MF + M2 + 4 * MB := by
    by_cases h : 11 / 10 < w.im
    · have h' : 11 / 10 < (w + 1).im := by simpa using h
      rw [s.globF_eq_hiF h']
      calc _ ≤ MF * (1 + ‖w + 1‖) := hF _ h'.le
        _ ≤ MF * 4 := by gcongr; linarith
        _ ≤ _ := by nlinarith
    · push Not at h
      rw [s.globF_add_one]
      refine (map_add_le_add _ _ _).trans ?_
      rw [seminorm_smul_complex]
      have := h2 w hw1 h hwr
      have := hB w hw1 h
      have := norm_pi_I_le
      have := apply_nonneg (SchwartzMap.seminorm ℝ p q) (s.globB w)
      nlinarith
  have n4 : ‖((t ^ 4)⁻¹ : ℂ)‖ ≤ 5 := by
    rw [norm_inv, norm_pow]
    have : (7 / 10 : ℝ) ^ 4 ≤ ‖t‖ ^ 4 := pow_le_pow_left₀ (by norm_num) htn 4
    calc (‖t‖ ^ 4)⁻¹ ≤ ((7 / 10 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) this
      _ ≤ 5 := by norm_num
  have e : s.cvec q x v τ 2 = evD q x v ((t ^ 4)⁻¹ • s.globF (w + 1)) := by
    change evD q x v (s.u2 τ) = _
    rw [s.u2_eq_u2V hS]; rfl
  rw [e]
  have hs0 := apply_nonneg (SchwartzMap.seminorm ℝ p q) (s.globF (w + 1))
  have hP : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
  calc _ ≤ SchwartzMap.seminorm ℝ p q ((t ^ 4)⁻¹ • s.globF (w + 1)) * ∏ j, ‖v j‖ :=
        pow_mul_norm_evD_le_seminorm p q x v _
    _ = ‖((t ^ 4)⁻¹ : ℂ)‖ * SchwartzMap.seminorm ℝ p q (s.globF (w + 1)) * ∏ j, ‖v j‖ := by
        rw [seminorm_smul_complex]
    _ ≤ 5 * (4 * MF + M2 + 4 * MB) * ∏ j, ‖v j‖ := by gcongr

/-- **`hbase`** (all three components): on `{|Re τ| ≤ 1/2, Im τ > 7/10}` the cocycle 3-vector
grows at most polynomially in `Im τ`, uniformly in `x` and `v`. -/
private theorem Sector.exists_cvec_base_bound (s : Sector) (p q : ℕ) :
    ∃ (M₀ : ℝ) (d₀ : ℕ), 0 ≤ M₀ ∧ ∀ (x : E8) (v : Fin q → E8) (τ : ℍ), |τ.re| ≤ 1 / 2 →
      7 / 10 < τ.im → ∀ i : Fin 3,
        ‖x‖ ^ p * ‖s.cvec q x v τ i‖ ≤ M₀ * (∏ j, ‖v j‖) * (1 + τ.im) ^ d₀ := by
  obtain ⟨MF, hMF, hF⟩ := s.exists_cvec_F_base_bound p q
  obtain ⟨A₁, N₁, hA₁, h₁⟩ := s.exists_cvec_U2_hi_bound p q
  obtain ⟨A₂, N₂, hA₂, h₂⟩ := s.exists_cvec_U2_left_bound p q
  obtain ⟨A₃, hA₃, h₃⟩ := s.exists_cvec_U2_band_bound p q
  refine ⟨MF + A₁ + A₂ + A₃, N₁ + N₂ + 1, by positivity, fun x v τ hre him i => ?_⟩
  have hX : 1 ≤ 1 + τ.im := by linarith
  have hP : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
  obtain ⟨hF0, hF1⟩ := hF x v τ hre him
  rw [← pow_one (1 + τ.im)] at hF0 hF1
  have hr := abs_le.mp hre
  fin_cases i
  · exact le_poly_mono hX hP hMF (by linarith) (by omega) hF0
  · exact le_poly_mono hX hP hMF (by linarith) (by omega) hF1
  · by_cases hhi : 11 / 10 < τ.im
    · by_cases hr1 : -1 / 25 ≤ τ.re
      · exact le_poly_mono hX hP hA₁ (by linarith) (by omega)
          (h₁ x v τ hhi hr1 (by linarith))
      · exact le_poly_mono hX hP hA₂ (by linarith) (by omega)
          (h₂ x v τ hhi (by linarith) (by linarith))
    · push Not at hhi
      have := h₃ x v τ him hhi hre
      rw [← mul_one (A₃ * _), ← pow_zero (1 + τ.im)] at this
      exact le_poly_mono hX hP hA₃ (by linarith) (by omega) this

/-- **Uniform small-height bound for the cocycle 3-vector**, unconditionally: Section 5J's
`exists_small_height_bound` with `hbase` from `exists_cvec_base_bound`. -/
private theorem Sector.exists_cvec_small_height (s : Sector) (p q : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (x : E8) (v : Fin q → E8), ∃ U : ℍ → Fin 3 → ℂ,
      (∀ τ : ℍ, 7 / 10 < τ.im → U τ = s.cvec q x v τ) ∧
      (∀ i : Fin 3, DifferentiableOn ℂ (fun w : ℂ => U (ofComplex w) i) upperHalfPlaneSet) ∧
      (∀ τ : ℍ, U ((1 : ℝ) +ᵥ τ) =
        matT s.sign *ᵥ U τ + cocycleTVec 4 s.sign (s.cErr q x v) τ) ∧
      ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → τ.im ≤ 3 → ∀ i : Fin 3,
        ‖x‖ ^ p * ‖U τ i‖ ≤ C * (∏ j, ‖v j‖) * τ.im⁻¹ ^ N := by
  obtain ⟨M₀, d₀, hM₀, hb⟩ := s.exists_cvec_base_bound p q
  exact s.exists_small_height_bound p q hM₀ hb

end U2Hbase2

/-! ### Section 6A: the `q`-coefficients of the `A`/`B` families

`hiCoef s p n` (`p = A, B`) is the `n`-th Fourier coefficient of `τ ↦ hiP s p τ`, extracted on the
segment `[0, 1] + 4i` as a Schwartz-valued integral (`exists_schwartz_setIntegral`: derivatives
under the integral via a second-order Taylor bound, continuity in `t` via Cauchy estimates). It is
radial, a Fourier `s`-eigenfunction, and has polynomial seminorm growth in `n` (Cauchy extraction at
height `1/n` of the global cocycle vector of Section 5M). -/

section HiCoef

open Metric
open scoped Matrix

/-- Second-order Taylor remainder of a Schwartz function's `m`-th derivative, evaluated. -/
private lemma norm_iteratedFDeriv_taylor_le (g : 𝓢(E8, ℂ)) (m : ℕ) (x h : E8) (v : Fin m → E8) :
    ‖iteratedFDeriv ℝ m g (x + h) v - iteratedFDeriv ℝ m g x v -
        iteratedFDeriv ℝ (m + 1) g x (Fin.cons h v)‖ ≤
      SchwartzMap.seminorm ℝ 0 (m + 2) g * (‖h‖ ^ 2 * ∏ i, ‖v i‖) := by
  set S := SchwartzMap.seminorm ℝ 0 (m + 2) g
  have hS : ∀ y, ‖iteratedFDeriv ℝ (m + 2) g y‖ ≤ S := fun y => by
    simpa using g.le_seminorm ℝ 0 (m + 2) y
  have hdiff : ∀ k y, DifferentiableAt ℝ (iteratedFDeriv ℝ k g) y := fun k y =>
    (g.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _) y
  -- Lipschitz bound for `D^{m+1} g`
  have hlip : ∀ y, ‖iteratedFDeriv ℝ (m + 1) g y - iteratedFDeriv ℝ (m + 1) g x‖ ≤
      S * ‖y - x‖ := fun y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff (m + 1) z)
      (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hS z) (Set.mem_univ x)
      (Set.mem_univ y)
  -- the scalar function along the segment
  set φ : ℝ → ℂ := fun s => iteratedFDeriv ℝ m g (x + s • h) v -
    s * iteratedFDeriv ℝ (m + 1) g x (Fin.cons h v)
  have hφ : ∀ s : ℝ, HasDerivAt φ (iteratedFDeriv ℝ (m + 1) g (x + s • h) (Fin.cons h v) -
      iteratedFDeriv ℝ (m + 1) g x (Fin.cons h v)) s := by
    intro s
    have h1 := (hdiff m (x + s • h)).hasFDerivAt
    rw [fderiv_iteratedFDeriv] at h1
    have h2 : HasDerivAt (fun s : ℝ => x + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add x
    have h3 := h1.comp_hasDerivAt s h2
    have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E8) ℂ
      v).hasFDerivAt.comp_hasDerivAt s h3
    have h5 := (hasDerivAt_id s).ofReal_comp.mul_const (iteratedFDeriv ℝ (m + 1) g x (Fin.cons h v))
    convert h4.sub h5 using 1
    · ext s; simp [φ]
    · simp [continuousMultilinearCurryLeftEquiv_apply]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := φ)
    (fun s _ => (hφ s).hasDerivWithinAt) (C := S * (‖h‖ ^ 2 * ∏ i, ‖v i‖)) (fun s hs => by
      rw [← sub_apply]
      calc ‖(iteratedFDeriv ℝ (m + 1) g (x + s • h) - iteratedFDeriv ℝ (m + 1) g x)
            (Fin.cons h v)‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) g (x + s • h) - iteratedFDeriv ℝ (m + 1) g x‖ *
              ∏ i, ‖(Fin.cons h v : Fin (m + 1) → E8) i‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ (S * ‖h‖) * (‖h‖ * ∏ i, ‖v i‖) := by
            rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            gcongr
            calc _ ≤ S * ‖x + s • h - x‖ := hlip _
              _ ≤ S * ‖h‖ := by
                have hS0 : 0 ≤ S := apply_nonneg _ _
                rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg hs.1]
                gcongr
                nlinarith [norm_nonneg h, hs.2.le]
        _ = S * (‖h‖ ^ 2 * ∏ i, ‖v i‖) := by ring)
  have e : φ 1 - φ 0 = iteratedFDeriv ℝ m g (x + h) v - iteratedFDeriv ℝ m g x v -
      iteratedFDeriv ℝ (m + 1) g x (Fin.cons h v) := by
    simp only [φ, one_smul, zero_smul, add_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, sub_zero]
    ring
  rwa [e] at key

/-- **Schwartz functions from segment integrals**: integrating a family of Schwartz functions
`t ↦ f t` against a continuous weight over `(0, 1]` gives a Schwartz function whose derivatives
are the integrals of the derivatives, provided each `t ↦ D^q (f t) x` is continuous on `[0, 1]`
and the seminorms are bounded there. -/
private lemma exists_schwartz_setIntegral (f : ℝ → 𝓢(E8, ℂ)) (c : ℝ → ℂ)
    (hc : ContinuousOn c (Set.Icc 0 1))
    (hcont : ∀ (q : ℕ) (x : E8), ContinuousOn (fun t => iteratedFDeriv ℝ q (f t) x) (Set.Icc 0 1))
    (hbd : ∀ k q : ℕ, ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, SchwartzMap.seminorm ℝ k q (f t) ≤ M) :
    ∃ g : 𝓢(E8, ℂ), ∀ (q : ℕ) (x : E8),
      iteratedFDeriv ℝ q g x = ∫ t in Set.Ioc (0 : ℝ) 1, c t • iteratedFDeriv ℝ q (f t) x := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩; simp [μ]
  obtain ⟨Bc, hBc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hsub ht
  -- measurability of the integrands
  have hmeas : ∀ (q : ℕ) (x : E8),
      AEStronglyMeasurable (fun t => c t • iteratedFDeriv ℝ q (f t) x) μ := fun q x =>
    ((hc.smul (hcont q x)).mono hsub).aestronglyMeasurable measurableSet_Ioc
  have hnorm : ∀ (k q : ℕ), ∃ M, ∀ x : E8, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖x‖ ^ k * ‖c t • iteratedFDeriv ℝ q (f t) x‖ ≤ M := by
    intro k q
    obtain ⟨M, hM⟩ := hbd k q
    refine ⟨Bc * M, fun x t ht => ?_⟩
    rw [norm_smul]
    have h1 := (f t).le_seminorm ℝ k q x
    have h2 := hM t ht
    have h3 := hBc t ht
    have h0 : 0 ≤ SchwartzMap.seminorm ℝ k q (f t) := apply_nonneg _ _
    calc ‖x‖ ^ k * (‖c t‖ * ‖iteratedFDeriv ℝ q (⇑(f t)) x‖)
        = ‖c t‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ q (⇑(f t)) x‖) := by ring
      _ ≤ Bc * M := mul_le_mul h3 (h1.trans h2) (by positivity) ((norm_nonneg _).trans h3)
  have hint : ∀ (q : ℕ) (x : E8), Integrable (fun t => c t • iteratedFDeriv ℝ q (f t) x) μ := by
    intro q x
    obtain ⟨M, hM⟩ := hnorm 0 q
    refine Integrable.of_bound (hmeas q x) M (hae.mono fun t ht => ?_)
    simpa using hM x t ht
  -- the candidate Taylor series
  let P : E8 → FormalMultilinearSeries ℝ E8 ℂ := fun x m =>
    ∫ t, c t • iteratedFDeriv ℝ m (f t) x ∂μ
  let G : E8 → ℂ := fun x => ∫ t, c t * f t x ∂μ
  have hP : HasFTaylorSeriesUpTo ∞ G P := by
    rw [hasFTaylorSeriesUpTo_top_iff' le_rfl]
    refine ⟨fun x => ?_, fun m x => ?_⟩
    · simp only [P, G, ContinuousMultilinearMap.curry0_apply]
      rw [ContinuousMultilinearMap.integral_apply (hint 0 x)]
      simp
    · obtain ⟨M2, hM2⟩ := hbd 0 (m + 2)
      have hM20 : 0 ≤ M2 := (apply_nonneg _ _).trans (hM2 0 ⟨le_rfl, zero_le_one⟩)
      have hBc0 : 0 ≤ Bc := (norm_nonneg _).trans (hBc 0 ⟨le_rfl, zero_le_one⟩)
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : E8 => ‖h‖ ^ 2) ?_
        (Asymptotics.isLittleO_norm_pow_id one_lt_two)
      refine Asymptotics.IsBigO.of_bound (Bc * M2) (Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      simp only [P, sub_apply, ContinuousMultilinearMap.curryLeft_apply]
      rw [ContinuousMultilinearMap.integral_apply (hint m (x + h)),
        ContinuousMultilinearMap.integral_apply (hint m x),
        ContinuousMultilinearMap.integral_apply (hint (m + 1) x)]
      have hi : ∀ q y (w : Fin q → E8),
          Integrable (fun t => (c t • iteratedFDeriv ℝ q (f t) y) w) μ :=
        fun q y w => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => E8) ℂ w).integrable_comp
          (hint q y)
      rw [← integral_sub (hi m (x + h) v) (hi m x v), ← integral_sub
        (show Integrable (fun t => (c t • iteratedFDeriv ℝ m (f t) (x + h)) v -
          (c t • iteratedFDeriv ℝ m (f t) x) v) μ from (hi m (x + h) v).sub (hi m x v))
        (hi (m + 1) x (Fin.cons h v))]
      have hb : ∀ᵐ t ∂μ, ‖(c t • iteratedFDeriv ℝ m (f t) (x + h)) v -
          (c t • iteratedFDeriv ℝ m (f t) x) v -
          (c t • iteratedFDeriv ℝ (m + 1) (f t) x) (Fin.cons h v)‖ ≤
            Bc * M2 * (‖h‖ ^ 2 * ∏ i, ‖v i‖) := hae.mono fun t ht => by
        simp only [smul_apply, smul_eq_mul, ← mul_sub, norm_mul]
        have h1 := norm_iteratedFDeriv_taylor_le (f t) m x h v
        have h2 := hM2 t ht
        calc ‖c t‖ * ‖_‖ ≤ Bc * (M2 * (‖h‖ ^ 2 * ∏ i, ‖v i‖)) := by
              gcongr
              · exact hBc t ht
              · exact h1.trans (by gcongr)
          _ = _ := by ring
      have := norm_integral_le_of_norm_le_const hb
      simpa [μ, mul_assoc] using this
  have hG : ContDiff ℝ ∞ G := hP.contDiff
  have hD : ∀ (q : ℕ) (x : E8), iteratedFDeriv ℝ q G x = P x q := fun q x =>
    (hP.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm
  refine ⟨⟨G, hG, fun k q => ?_⟩, fun q x => hD q x⟩
  obtain ⟨M, hM⟩ := hnorm k q
  refine ⟨M, fun x => ?_⟩
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ q G x‖ ≤ M
  rw [hD q x]
  have hb : ∀ᵐ t ∂μ, ‖(‖x‖ ^ k) • (c t • iteratedFDeriv ℝ q (f t) x)‖ ≤ M :=
    hae.mono fun t ht => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hM x t ht
  have := norm_integral_le_of_norm_le_const hb
  rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  simpa [μ] using this

/-- **Cauchy estimate ⇒ operator-norm continuity**: if every scalar evaluation
`w ↦ D^q (F w) x v` is holomorphic near `closedBall w₀ (2r)` and `‖D^q (F w) x‖ ≤ M` there, then
`w ↦ D^q (F w) x` is continuous at `w₀` in operator norm. -/
private lemma continuousAt_iteratedFDeriv_of_holo (F : ℂ → 𝓢(E8, ℂ)) {w₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (q : ℕ) (x : E8)
    (hd : ∀ w ∈ closedBall w₀ (2 * r), ∀ v : Fin q → E8,
      DifferentiableAt ℂ (fun w => iteratedFDeriv ℝ q (F w) x v) w)
    (hM : ∀ w ∈ closedBall w₀ (2 * r), ‖iteratedFDeriv ℝ q (F w) x‖ ≤ M) :
    ContinuousAt (fun w => iteratedFDeriv ℝ q (F w) x) w₀ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w₀ (mem_closedBall_self (by positivity)))
  have hlip : ∀ w ∈ ball w₀ r,
      ‖iteratedFDeriv ℝ q (F w) x - iteratedFDeriv ℝ q (F w₀) x‖ ≤ M / r * ‖w - w₀‖ := by
    intro w hw
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    set h : ℂ → ℂ := fun w => iteratedFDeriv ℝ q (F w) x v
    have hball : ∀ w' ∈ ball w₀ r, closedBall w' r ⊆ closedBall w₀ (2 * r) := by
      intro w' hw' z hz
      rw [mem_closedBall] at hz ⊢; rw [mem_ball] at hw'
      linarith [dist_triangle z w' w₀]
    have hderiv : ∀ w' ∈ ball w₀ r, ‖deriv h w'‖ ≤ M * (∏ i, ‖v i‖) / r := by
      intro w' hw'
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun z hz => ?_
      · refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball _ hr.ne']
        exact fun z hz => (hd z (hball w' hw' hz) v).differentiableWithinAt
      · have hz' := hball w' hw' (sphere_subset_closedBall hz)
        calc ‖h z‖ ≤ ‖iteratedFDeriv ℝ q (F z) x‖ * ∏ i, ‖v i‖ :=
              ContinuousMultilinearMap.le_opNorm _ v
          _ ≤ M * ∏ i, ‖v i‖ := by gcongr; exact hM z hz'
    have := (convex_ball w₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hd z (ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith)) hz) v) hderiv (mem_ball_self hr) hw
    simp only [sub_apply]
    calc ‖h w - h w₀‖ ≤ M * (∏ i, ‖v i‖) / r * ‖w - w₀‖ := this
      _ = M / r * ‖w - w₀‖ * ∏ i, ‖v i‖ := by ring
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun w => M / r * ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
    have : Tendsto (fun w => ‖w - w₀‖) (𝓝 w₀) (𝓝 0) := by
      have := ((continuous_id.sub continuous_const).norm.tendsto w₀ :
        Tendsto (fun w : ℂ => ‖w - w₀‖) (𝓝 w₀) (𝓝 ‖w₀ - w₀‖))
      simpa using this
    simpa using this.const_mul (M / r)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [ball_mem_nhds w₀ hr] with w hw using hlip w hw

/-! #### The coefficient segment `t ↦ t + 4i` -/

private lemma im_ge_of_mem_closedBall {w w₀ : ℂ} {R : ℝ} (hw : w ∈ Metric.closedBall w₀ R) :
    w₀.im - R ≤ w.im := by
  have h1 := Complex.abs_im_le_norm (w - w₀)
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  rw [Complex.sub_im] at h1
  linarith [neg_abs_le (w.im - w₀.im)]

private lemma Sector.hiP_seg_cont (s : Sector) {p : Part} (hp : p ≠ .F) (q : ℕ) (x : E8) :
    Continuous (fun t : ℝ => iteratedFDeriv ℝ q (s.hiP p ((t : ℂ) + I * 4)) x) := by
  obtain ⟨M, -, hM⟩ := s.exists_hiP_seminorm_bound hp 0 q
  rw [continuous_iff_continuousAt]
  intro t
  have him : ∀ w ∈ Metric.closedBall ((t : ℂ) + I * 4) (2 * 1), 2 ≤ w.im := fun w hw => by
    have := im_ge_of_mem_closedBall hw
    simp at this; linarith
  have h := continuousAt_iteratedFDeriv_of_holo (s.hiP p) (w₀ := (t : ℂ) + I * 4) one_pos q x
    (fun w hw v => s.differentiableAt_hiP hp (by linarith [him w hw]) q x v)
    (fun w hw => (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ q x).trans
      (hM w (by linarith [him w hw])))
  exact h.comp (f := fun t : ℝ => (t : ℂ) + I * 4) (by fun_prop : Continuous fun t : ℝ =>
    (t : ℂ) + I * 4).continuousAt

/-- The Fourier weight `e^{-2πin(t + 4i)}` on the coefficient segment. -/
private def coefW (n : ℕ) (t : ℝ) : ℂ := cexp (-2 * π * I * (n : ℂ) * ((t : ℂ) + I * 4))

private lemma continuous_coefW (n : ℕ) : Continuous (coefW n) := by
  unfold coefW; fun_prop

private lemma Sector.exists_hiCoef (s : Sector) {p : Part} (hp : p ≠ .F) (n : ℕ) :
    ∃ g : 𝓢(E8, ℂ), ∀ (q : ℕ) (x : E8), iteratedFDeriv ℝ q g x =
      ∫ t in Set.Ioc (0 : ℝ) 1, coefW n t • iteratedFDeriv ℝ q (s.hiP p ((t : ℂ) + I * 4)) x :=
  exists_schwartz_setIntegral _ _ (continuous_coefW n).continuousOn
    (fun q x => (s.hiP_seg_cont hp q x).continuousOn)
    (fun k q => by
      obtain ⟨M, -, hM⟩ := s.exists_hiP_seminorm_bound hp k q
      exact ⟨M, fun t _ => hM _ (by simp; norm_num)⟩)

/-- The `n`-th `q`-coefficient of the `A`/`B` part `p` of sector `s`, extracted on the segment
`[0, 1] + 4i` (`0` for `p = F`). -/
private def Sector.hiCoef (s : Sector) (p : Part) (n : ℕ) : 𝓢(E8, ℂ) :=
  if hp : p ≠ .F then (s.exists_hiCoef hp n).choose else 0

private lemma Sector.iteratedFDeriv_hiCoef (s : Sector) {p : Part} (hp : p ≠ .F) (n q : ℕ)
    (x : E8) (v : Fin q → E8) :
    iteratedFDeriv ℝ q (s.hiCoef p n) x v = ∫ t in Set.Ioc (0 : ℝ) 1,
      coefW n t * iteratedFDeriv ℝ q (s.hiP p ((t : ℂ) + I * 4)) x v := by
  have hint : IntegrableOn
      (fun t : ℝ => coefW n t • iteratedFDeriv ℝ q (s.hiP p ((t : ℂ) + I * 4)) x)
      (Set.Ioc 0 1) :=
    (((continuous_coefW n).smul (s.hiP_seg_cont hp q x)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  unfold Sector.hiCoef
  rw [dite_eq_left hp, (s.exists_hiCoef hp n).choose_spec q x,
    ContinuousMultilinearMap.integral_apply hint]
  rfl

private lemma Sector.hiCoef_apply (s : Sector) {p : Part} (hp : p ≠ .F) (n : ℕ) (x : E8) :
    s.hiCoef p n x = ∫ t in Set.Ioc (0 : ℝ) 1, coefW n t * s.hiP p ((t : ℂ) + I * 4) x := by
  have h := s.iteratedFDeriv_hiCoef hp n 0 x Fin.elim0
  simpa only [iteratedFDeriv_zero_apply] using h

private lemma Sector.hiCoef_radial (s : Sector) {p : Part} (hp : p ≠ .F) (n : ℕ) :
    Radial (s.hiCoef p n) := by
  intro e e' he
  rw [s.hiCoef_apply hp, s.hiCoef_apply hp]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [s.hiP_radial hp (by simp; norm_num) e e' he]

/-! #### The `A`/`B` combinations of the cocycle vector -/

/-- `B = (F(τ+1) − F(τ))/(πi)`, `A = F(τ) − τ (F(τ+1) − F(τ))`, from `a = F(τ)`, `b = F(τ+1)`. -/
private def abComb (p : Part) (τ a b : ℂ) : ℂ :=
  if p = .B then (b - a) / (π * I) else a - τ * (b - a)

private lemma abComb_shift (p : Part) (τ a b : ℂ) :
    abComb p (τ + 1) b (-a + 2 * b) = abComb p τ a b := by
  unfold abComb; split_ifs <;> ring

private lemma Sector.evD_hiP_eq (s : Sector) {p : Part} (hp : p ≠ .F) (q : ℕ) (x : E8)
    (v : Fin q → E8) {τ : ℂ} (h : 11 / 10 < τ.im) :
    evD q x v (s.hiP p τ) =
      abComb p τ (evD q x v (s.globF τ)) (evD q x v (s.globF (τ + 1))) := by
  have hB : s.globB τ = s.hiP .B τ := by unfold Sector.globB; rw [ite_eq_left h]
  have r1 := congrArg (evD q x v) (s.globF_add_one τ)
  have r0 := congrArg (evD q x v) (s.globF_eq_hiF h)
  simp only [evD, iteratedFDeriv_schwartz_add, iteratedFDeriv_schwartz_smul, hB,
    Sector.hiF] at r0 r1 ⊢
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  unfold abComb
  cases p
  · rw [ite_eq_right (by decide), r1, r0]; ring
  · rw [ite_eq_left rfl, r1]; field_simp; ring
  · exact absurd rfl hp


private lemma norm_abComb_le (p : Part) {τ a b : ℂ} {c A : ℝ} (hτ : ‖τ‖ ≤ 7 / 2) (hc : 0 ≤ c)
    (ha : c * ‖a‖ ≤ A) (hb : c * ‖b‖ ≤ A) : c * ‖abComb p τ a b‖ ≤ 8 * A := by
  have hA : 0 ≤ A := (mul_nonneg hc (norm_nonneg a)).trans ha
  have hab : c * ‖b - a‖ ≤ 2 * A := by
    calc c * ‖b - a‖ ≤ c * (‖b‖ + ‖a‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * A := by linarith
  unfold abComb
  split_ifs
  · rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, ← mul_div_assoc, div_le_iff₀ Real.pi_pos]
    nlinarith [Real.two_le_pi]
  · calc c * ‖a - τ * (b - a)‖ ≤ c * (‖a‖ + ‖τ‖ * ‖b - a‖) := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul])
      _ = c * ‖a‖ + ‖τ‖ * (c * ‖b - a‖) := by ring
      _ ≤ A + 7 / 2 * (2 * A) := by gcongr
      _ ≤ 8 * A := by linarith

private lemma cocycle_shift01 {σ : ℂ} {E : ℍ → ℂ} {U : ℍ → Fin 3 → ℂ} {τ : ℍ}
    (h : U ((1 : ℝ) +ᵥ τ) = matT σ *ᵥ U τ + cocycleTVec 4 σ E τ) :
    U ((1 : ℝ) +ᵥ τ) 0 = U τ 1 ∧ U ((1 : ℝ) +ᵥ τ) 1 = -U τ 0 + 2 * U τ 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Fin.isValue, matT, Matrix.cons_mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, one_mul, zero_add, Matrix.cons_val,
    add_zero, neg_mul, Matrix.empty_mulVec, cocycleTVec, sl_moeb, Pi.add_apply] at h0 h1
  exact ⟨h0, h1⟩

/-- **Polynomial seminorm growth of the coefficients** (from the uniform small-height bound of
the cocycle vector, via Cauchy extraction at height `1/k`). -/
private theorem Sector.hiCoef_polyGrowth (s : Sector) {p : Part} (hp : p ≠ .F) :
    PolySeminormGrowth (fun k : Set.Ici 1 => s.hiCoef p k.1) := by
  intro pw q
  obtain ⟨C, N, hC, hU⟩ := s.exists_cvec_small_height pw q
  set B := Real.exp (2 * π) * (8 * C)
  refine ⟨B, N, by positivity, fun k => ?_⟩
  have hk : 1 ≤ k.1 := k.2
  refine SchwartzMap.seminorm_le_bound ℝ pw q _ (by positivity) fun x => ?_
  have key : ∀ v : Fin q → E8, ‖x‖ ^ pw * ‖iteratedFDeriv ℝ q (s.hiCoef p k.1) x v‖ ≤
      B * (k.1 : ℝ) ^ N * ∏ i, ‖v i‖ := by
    intro v
    obtain ⟨U, hU7, hUd, hUT, hUb⟩ := hU x v
    set c : ℝ := ‖x‖ ^ pw
    have hc : 0 ≤ c := by positivity
    set g : ℍ → ℂ := fun τ => (c : ℂ) * abComb p τ (U τ 0) (U τ 1)
    have hper : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ := by
      intro τ
      obtain ⟨e0, e1⟩ := cocycle_shift01 (hUT τ)
      simp only [g, e0, e1]
      rw [show (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) + 1 by
        rw [UpperHalfPlane.coe_vadd]; push_cast; ring, abComb_shift]
    have hdiff : DifferentiableOn ℂ (g ∘ ofComplex) upperHalfPlaneSet := by
      have hid : DifferentiableOn ℂ (fun w : ℂ => ((ofComplex w : ℍ) : ℂ)) upperHalfPlaneSet :=
        differentiableOn_id.congr fun w hw => coe_ofComplex hw
      have h0 := hUd 0
      have h1 := hUd 1
      simp only [g, Function.comp_def, abComb]
      split_ifs
      · exact ((h1.sub h0).div_const _).const_mul _
      · exact (h0.sub (hid.mul (h1.sub h0))).const_mul _
    have hbd0 : ∀ τ : ℍ, |τ.re| ≤ 1 / 2 → τ.im ≤ 1 →
        ‖g τ‖ ≤ (8 * C * ∏ i, ‖v i‖) * τ.im⁻¹ ^ N := by
      intro τ hre him
      have hτ : ‖(τ : ℂ)‖ ≤ 7 / 2 := by
        have := Complex.norm_le_abs_re_add_abs_im (τ : ℂ)
        rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, abs_of_pos τ.im_pos] at this
        linarith
      have h := norm_abComb_le p hτ hc (hUb τ hre (by linarith) 0) (hUb τ hre (by linarith) 1)
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      linarith
    have hbd : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ 1 → τ.im ≤ 1 →
        ‖g τ‖ ≤ (8 * C * ∏ i, ‖v i‖) * τ.im⁻¹ ^ N := by
      intro τ h0 h1 him
      by_cases hh : τ.re ≤ 1 / 2
      · exact hbd0 τ (abs_le.mpr ⟨by linarith, hh⟩) him
      · set τ' : ℍ := (-1 : ℝ) +ᵥ τ
        have hτ' : (1 : ℝ) +ᵥ τ' = τ := by
          apply UpperHalfPlane.ext; simp [τ']
        have hre : τ'.re = τ.re - 1 := by simp [τ']; ring
        have him' : τ'.im = τ.im := by simp [τ']
        rw [← hτ', hper, hτ', ← him']
        exact hbd0 τ' (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    have h1 := norm_fourierCoeffAt_le_of_poly_bound hdiff hper hbd (Y := 4) (by norm_num) hk
    have h2 : fourierCoeffAt g 4 (by norm_num) k.1 =
        (c : ℂ) * iteratedFDeriv ℝ q (s.hiCoef p k.1) x v := by
      rw [s.iteratedFDeriv_hiCoef hp, fourierCoeffAt, intervalIntegral.integral_of_le zero_le_one,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      have hτ : (7 / 10 : ℝ) < (⟨(t : ℂ) + I * ((4 : ℝ) : ℂ), by simp⟩ : ℍ).im := by
        change (7 / 10 : ℝ) < ((t : ℂ) + I * ((4 : ℝ) : ℂ)).im
        simp; norm_num
      simp only [g, hU7 _ hτ, Sector.cvec, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← s.evD_hiP_eq hp q x v (by simp; norm_num)]
      unfold coefW evD
      push_cast
      ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at h1
    calc c * ‖iteratedFDeriv ℝ q (s.hiCoef p k.1) x v‖
        ≤ Real.exp (2 * π) * (8 * C * ∏ i, ‖v i‖) * (k.1 : ℝ) ^ N := h1
      _ = B * (k.1 : ℝ) ^ N * ∏ i, ‖v i‖ := by ring
  rcases (pow_nonneg (norm_nonneg x) pw).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  · have hop : ‖iteratedFDeriv ℝ q (s.hiCoef p k.1) x‖ ≤ B * (k.1 : ℝ) ^ N / ‖x‖ ^ pw := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ h0, mul_comm]
      exact key v
    calc ‖x‖ ^ pw * ‖iteratedFDeriv ℝ q (s.hiCoef p k.1) x‖
        ≤ ‖x‖ ^ pw * (B * (k.1 : ℝ) ^ N / ‖x‖ ^ pw) := by gcongr
      _ = B * (k.1 : ℝ) ^ N := by field_simp

end HiCoef

section HiCoefFourier

private lemma one_add_pow_nine_le (a : ℝ) (ha : 0 ≤ a) : (1 + a) ^ 9 ≤ 2 ^ 9 * (1 + a ^ 9) := by
  rcases le_total a 1 with h | h
  · have : (1 + a) ^ 9 ≤ 2 ^ 9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
    nlinarith [pow_nonneg ha 9]
  · have : (1 + a) ^ 9 ≤ (2 * a) ^ 9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
    rw [mul_pow] at this
    nlinarith [pow_nonneg ha 9]

/-- **Fourier transform of a segment integral of Schwartz functions** (Fubini). -/
private lemma fourier_setIntegral (f : ℝ → 𝓢(E8, ℂ)) (c : ℝ → ℂ) (hc : Continuous c)
    (hf : ∀ x, Continuous fun t => f t x)
    (hbd : ∀ k : ℕ, ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) 1, SchwartzMap.seminorm ℝ k 0 (f t) ≤ M)
    (g : 𝓢(E8, ℂ)) (hg : ∀ x, g x = ∫ t in Set.Ioc (0 : ℝ) 1, c t * f t x) (ξ : E8) :
    𝓕 (g : E8 → ℂ) ξ = ∫ t in Set.Ioc (0 : ℝ) 1, c t * 𝓕 (f t : E8 → ℂ) ξ := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨Bc, hBc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨M0, hM0⟩ := hbd 0
  obtain ⟨M9, hM9⟩ := hbd 9
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Set.Ioc_subset_Icc_self ht
  set H : E8 → ℝ → ℂ := fun x t => 𝐞 (-inner ℝ x ξ) • (c t * f t x)
  have hpt : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H x t‖ ≤
      Bc * (2 ^ 9 * (M0 + M9)) * (1 + ‖x‖) ^ (-(9 : ℝ)) := by
    intro x t ht
    have h0 := (f t).le_seminorm ℝ 0 0 x
    have h9 := (f t).le_seminorm ℝ 9 0 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0 h9
    have hx : 0 < 1 + ‖x‖ := by positivity
    have key : (1 + ‖x‖) ^ 9 * ‖f t x‖ ≤ 2 ^ 9 * (M0 + M9) := by
      calc (1 + ‖x‖) ^ 9 * ‖f t x‖ ≤ 2 ^ 9 * (1 + ‖x‖ ^ 9) * ‖f t x‖ := by
            gcongr; exact one_add_pow_nine_le _ (norm_nonneg x)
        _ = 2 ^ 9 * (‖f t x‖ + ‖x‖ ^ 9 * ‖f t x‖) := by ring
        _ ≤ 2 ^ 9 * (M0 + M9) := by
            gcongr
            · exact h0.trans (hM0 t ht)
            · exact h9.trans (hM9 t ht)
    rw [Real.rpow_neg hx.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [H, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hft : ‖f t x‖ ≤ 2 ^ 9 * (M0 + M9) * ((1 + ‖x‖) ^ 9)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]; exact key
    calc ‖c t‖ * ‖f t x‖ ≤ Bc * (2 ^ 9 * (M0 + M9) * ((1 + ‖x‖) ^ 9)⁻¹) :=
          mul_le_mul (hBc t ht) hft (norm_nonneg _) ((norm_nonneg _).trans (hBc t ht))
      _ = _ := by ring
  have hmeas : StronglyMeasurable (Function.uncurry H) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := H)
      (fun t => ?_) (fun x => ?_)
    · change Continuous fun x => 𝐞 (-inner ℝ x ξ) • (c t * f t x)
      simp only [Circle.smul_def, smul_eq_mul]
      exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg)).mul (continuous_const.mul (f t).continuous)
    · exact (continuous_const.smul (hc.mul (hf x))).stronglyMeasurable
  have hint : Integrable (Function.uncurry H) ((volume : Measure E8).prod μ) := by
    have hI : Integrable (fun z : E8 × ℝ =>
        (Bc * (2 ^ 9 * (M0 + M9)) * (1 + ‖z.1‖) ^ (-(9 : ℝ))) * (1 : ℝ))
        ((volume : Measure E8).prod μ) :=
      ((integrable_one_add_norm (by simp; norm_num)).const_mul _).mul_prod (integrable_const _)
    refine hI.mono' hmeas.aestronglyMeasurable ?_
    rw [show (volume : Measure E8).prod μ = ((volume : Measure E8).prod volume).restrict
      (Set.univ ×ˢ Set.Ioc 0 1) by rw [← Measure.prod_restrict, Measure.restrict_univ]]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with z hz
    rw [mul_one]
    exact hpt z.1 z.2 (Set.Ioc_subset_Icc_self hz.2)
  rw [fourier_eq]
  have e1 : ∀ x, 𝐞 (-inner ℝ x ξ) • g x = ∫ t, H x t ∂μ := fun x => by
    rw [hg x]; simp only [H, Circle.smul_def, smul_eq_mul]; exact (integral_const_mul _ _).symm
  simp only [e1]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [H, fourier_eq]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- **The coefficients are Fourier `s`-eigenfunctions.** -/
private lemma Sector.fourier_hiCoef (s : Sector) {p : Part} (hp : p ≠ .F) (n : ℕ) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (s.hiCoef p n) = s.sign • s.hiCoef p n := by
  ext ξ
  rw [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe,
    fourier_setIntegral (fun t => s.hiP p ((t : ℂ) + I * 4)) (coefW n) (continuous_coefW n)
      (fun x => by
        have := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E8) ℂ
          Fin.elim0).continuous.comp (s.hiP_seg_cont hp 0 x)
        simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this)
      (fun k => by
        obtain ⟨M, -, hM⟩ := s.exists_hiP_seminorm_bound hp k 0
        exact ⟨M, fun t _ => hM _ (by simp; norm_num)⟩)
      _ (s.hiCoef_apply hp n) ξ]
  rw [smul_apply, s.hiCoef_apply hp, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have h := congrArg (fun f : 𝓢(E8, ℂ) => f ξ)
    (s.fourier_hiP hp (τ := (t : ℂ) + I * 4) (by simp; norm_num))
  simp only [FourierTransform.fourierCLM_apply, SchwartzMap.fourier_coe, smul_apply,
    smul_eq_mul] at h
  rw [h]; ring

end HiCoefFourier


/-! ### Section 5N: the `A`/`B` parts of `F` vanish at `i∞` -/

section CuspVanishing

open MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay

/-- The `A`/`B` kernels at a fixed point `z` (`Im z ≥ 1/2`) tend to `0` as `Im τ → ∞`. -/
private lemma Sector.tendsto_kerP_cusp (s : Sector) {p : Part} (hp : p ≠ .F) {z : ℍ}
    (hz : 1 / 2 ≤ z.im) :
    Tendsto (fun τ : ℂ => s.kerP p (ofComplex τ) z) (comap Complex.im atTop) (𝓝 0) := by
  obtain ⟨Y₁, C₁, hY₁, hC₁, h₁⟩ := exists_plus_AB_tau_decay z
  obtain ⟨Y₂, C₂, hY₂, hC₂, h₂⟩ := exists_minus_AB_tau_decay hz
  have hexp : Tendsto (fun τ : ℂ => (C₁ + C₂) * Real.exp (-2 * π * τ.im))
      (comap Complex.im atTop) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ => Real.exp (-2 * π * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
    simpa using (h0.comp tendsto_comap).const_mul (C₁ + C₂)
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (max Y₁ Y₂))] with τ hτ
  have h0 : 0 < τ.im := by linarith [le_max_left Y₁ Y₂]
  have him : (ofComplex τ).im = τ.im := (ofComplex_re_im h0).2
  have hτ1 : Y₁ ≤ (ofComplex τ).im := him ▸ (le_max_left _ _).trans hτ
  have hτ2 : Y₂ ≤ (ofComplex τ).im := him ▸ (le_max_right _ _).trans hτ
  have he : 0 ≤ Real.exp (-2 * π * τ.im) := (Real.exp_pos _).le
  obtain ⟨a1, b1⟩ := h₁ _ hτ1
  obtain ⟨a2, b2⟩ := h₂ _ hτ2
  rw [him] at a1 b1 a2 b2
  cases s <;> cases p
  · exact a1.trans (by gcongr; linarith)
  · exact b1.trans (by gcongr; linarith)
  · exact absurd rfl hp
  · exact a2.trans (by gcongr; linarith)
  · exact b2.trans (by gcongr; linarith)
  · exact absurd rfl hp

/-- `Im (S • w) ≥ 1/2` on the contour line `Im w = 1`, `|Re w| ≤ 1`. -/
private lemma half_le_im_S_line_one {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    1 / 2 ≤ (ModularGroup.S • ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)).im := by
  rw [ofComplex_line one_pos]
  rw [UpperHalfPlane.im, coe_S_smul]
  simp only [Complex.neg_im, Complex.inv_im, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  norm_num
  rw [neg_div, neg_neg, div_le_div_iff₀ (by norm_num) (by nlinarith)]
  nlinarith

/-- The `S`-transformed `A`/`B` kernels at a point `w` of the contour line tend to `0`. -/
private lemma Sector.tendsto_g3P_line_cusp (s : Sector) {p : Part} (hp : p ≠ .F) {x : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    Tendsto (fun τ : ℂ => s.g3P p (ofComplex τ) (ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I)))
      (comap Complex.im atTop) (𝓝 0) := by
  have h := (s.tendsto_kerP_cusp hp (half_le_im_S_line_one hx1 hx2)).const_mul
    (s.sign * ((ofComplex ((x : ℂ) + ((1 : ℝ) : ℂ) * I) : ℍ) : ℂ) ^ 2)
  rw [mul_zero] at h
  refine h.congr fun τ => ?_
  rw [s.g3P_def]

/-- Eventually (in the cusp filter) `Im τ ≥ 11/10`, in `ℍ`-coordinates. -/
private lemma eventually_cusp_hi :
    ∀ᶠ τ : ℂ in comap Complex.im atTop, 11 / 10 ≤ τ.im ∧ 11 / 10 ≤ (ofComplex τ).im := by
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (11 / 10 : ℝ))] with τ hτ
  exact ⟨hτ, by rw [(ofComplex_re_im (by linarith : (0 : ℝ) < τ.im)).2]; exact hτ⟩

private lemma norm_cexp_neg_mul_le_one {a : ℝ} (ha : 0 ≤ a) : ‖cexp (-(a : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]; simpa using ha

/-- `T_up` of the `A`/`B` part vanishes at the cusp. -/
private lemma Sector.tendsto_Tup_cusp (s : Sector) {p : Part} (hp : p ≠ .F) {r2 : ℝ}
    (hr : 0 ≤ r2) :
    Tendsto (fun τ : ℂ => TupVal 1 (s.kerP p (ofComplex τ)) r2) (comap Complex.im atTop)
      (𝓝 0) := by
  obtain ⟨C, hC, h₁⟩ := s.exists_bound_hi_on_ray_AB hp
  have hint : Tendsto (fun τ : ℂ => ∫ t in Set.Ioi (1 : ℝ),
      s.kerP p (ofComplex τ) (ofComplex (I * (t : ℂ))) * cexp (-π * (t : ℂ) * (r2 : ℂ)))
      (comap Complex.im atTop) (𝓝 (∫ t in Set.Ioi (1 : ℝ), (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C * Real.exp (-π * t))
      ?_ ?_ ?_ ?_
    · filter_upwards [eventually_cusp_hi] with τ hτ
      exact (s.aestronglyMeasurable_kerP_ray p hτ.2).mul
        (by fun_prop : Continuous fun t : ℝ => cexp (-π * (t : ℂ) * (r2 : ℂ))).aestronglyMeasurable
    · filter_upwards [eventually_cusp_hi] with τ hτ
      have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ (ofComplex τ).im :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with t ht ht1
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
      rw [norm_mul, ofComplex_I_mul ht0]
      have hk := h₁ (ofComplex τ) hτ.2 t ht0 ht1
        (imPt_orbit_disjoint_of_ne (by linarith [hτ.2]) ht0 ht1 ht)
      have he : ‖cexp (-π * (t : ℂ) * (r2 : ℂ))‖ ≤ 1 := by
        have : -π * (t : ℂ) * (r2 : ℂ) = -((π * t * r2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact norm_cexp_neg_mul_le_one (by positivity)
      calc _ ≤ C * Real.exp (-π * t) * 1 := by gcongr
        _ = _ := mul_one _
    · exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -π < 0) 1).const_mul C
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht1
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
      have h := (s.tendsto_kerP_cusp hp (z := imPt t ht0)
        (by simp only [imPt, UpperHalfPlane.im]; simp; linarith [ht1.le])).mul_const
        (cexp (-π * (t : ℂ) * (r2 : ℂ)))
      rw [zero_mul] at h
      simpa only [ofComplex_I_mul ht0] using h
  rw [MeasureTheory.integral_zero] at hint
  have h2 := hint.const_mul (2 * I)
  rw [mul_zero] at h2
  exact h2

/-- `T_vert` of the `A`/`B` part (height `1`) vanishes at the cusp. -/
private lemma Sector.tendsto_Tvert_cusp (s : Sector) {p : Part} (hp : p ≠ .F) {r2 : ℝ}
    (hr : 0 ≤ r2) :
    Tendsto (fun τ : ℂ => TvertVal s 1 (s.kerP p (ofComplex τ)) r2) (comap Complex.im atTop)
      (𝓝 0) := by
  obtain ⟨C, hC, h₁⟩ := s.exists_bound_hi_on_ray_AB hp
  have hint : Tendsto (fun τ : ℂ => ∫ u in Set.Ioi (1 : ℝ),
      ((u : ℂ) ^ 4)⁻¹ * s.kerP p (ofComplex τ) (ofComplex (I * (u : ℂ))) *
        cexp (-π * (r2 : ℂ) / (u : ℂ)))
      (comap Complex.im atTop) (𝓝 (∫ u in Set.Ioi (1 : ℝ), (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => C * Real.exp (-π * t))
      ?_ ?_ ?_ ?_
    · filter_upwards [eventually_cusp_hi] with τ hτ
      refine (ContinuousOn.aestronglyMeasurable (s := Set.Ioi (1 : ℝ)) ?_ measurableSet_Ioi).mul
        (s.aestronglyMeasurable_kerP_ray p hτ.2) |>.mul
        (ContinuousOn.aestronglyMeasurable (s := Set.Ioi (1 : ℝ)) ?_ measurableSet_Ioi)
      · refine ContinuousOn.inv₀ (by fun_prop) fun u hu => ?_
        have : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.out])
        exact pow_ne_zero _ this
      · refine ContinuousOn.cexp (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_)
        exact Complex.ofReal_ne_zero.mpr (by linarith [hu.out])
    · filter_upwards [eventually_cusp_hi] with τ hτ
      have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioi (1 : ℝ))), u ≠ (ofComplex τ).im :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with t ht ht1
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
      rw [norm_mul, norm_mul, ofComplex_I_mul ht0]
      have hk := h₁ (ofComplex τ) hτ.2 t ht0 ht1
        (imPt_orbit_disjoint_of_ne (by linarith [hτ.2]) ht0 ht1 ht)
      have he : ‖cexp (-π * (r2 : ℂ) / (t : ℂ))‖ ≤ 1 := by
        have : -π * (r2 : ℂ) / (t : ℂ) = -((π * r2 / t : ℝ) : ℂ) := by push_cast; ring
        rw [this]; exact norm_cexp_neg_mul_le_one (by positivity)
      have hu4 : ‖((t : ℂ) ^ 4)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ ht1.le)
      calc _ ≤ 1 * (C * Real.exp (-π * t)) * 1 := by gcongr
        _ = _ := by ring
    · exact (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -π < 0) 1).const_mul C
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht1
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht1
      have h := ((s.tendsto_kerP_cusp hp (z := imPt t ht0)
        (by simp only [imPt, UpperHalfPlane.im]; simp; linarith [ht1.le])).const_mul
        ((t : ℂ) ^ 4)⁻¹).mul_const (cexp (-π * (r2 : ℂ) / (t : ℂ)))
      rw [mul_zero, zero_mul] at h
      simpa only [ofComplex_I_mul ht0] using h
  rw [MeasureTheory.integral_zero] at hint
  have h2 := hint.const_mul (-s.sign * I)
  rw [mul_zero] at h2
  unfold TvertVal
  simpa only [inv_one] using h2

/-- The norm of the Gaussian phase on the line `Im = 1` is at most `1`. -/
private lemma norm_cexp_line_one_le {x r2 : ℝ} (hr : 0 ≤ r2) :
    ‖cexp (π * I * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.pi_pos]

/-- `T_horL` of the `A`/`B` part (height `1`) vanishes at the cusp. -/
private lemma Sector.tendsto_ThorL_cusp (s : Sector) {p : Part} (hp : p ≠ .F) {r2 : ℝ}
    (hr : 0 ≤ r2) :
    Tendsto (fun τ : ℂ => ThorLVal 1 (s.g3P p (ofComplex τ)) r2) (comap Complex.im atTop)
      (𝓝 0) := by
  obtain ⟨C, hC, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := comap Complex.im atTop) (f := fun _ => (0 : ℂ)) (a := -1) (b := 0) (μ := volume)
    (F := fun τ : ℂ => fun x : ℝ => s.g3P p (ofComplex τ)
      (ofComplex (((x + 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ)))
    (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · simpa [ThorLVal] using h
  · filter_upwards [eventually_cusp_hi] with τ hτ
    exact ((s.continuous_g3P_line_one p hτ.2 (continuous_id.add continuous_const)).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [eventually_cusp_hi] with τ hτ
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [norm_mul]
    calc _ ≤ C * 1 := by
          gcongr
          · exact h₂ _ hτ.2 _ (by linarith [hx.1]) (by linarith [hx.2])
          · exact norm_cexp_line_one_le hr
      _ = C := mul_one _
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have h := (s.tendsto_g3P_line_cusp hp (x := x + 1) (by linarith [hx.1])
      (by linarith [hx.2])).mul_const (cexp (π * I * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ)))
    rw [zero_mul] at h
    exact h

/-- `T_horR` of the `A`/`B` part (height `1`) vanishes at the cusp. -/
private lemma Sector.tendsto_ThorR_cusp (s : Sector) {p : Part} (hp : p ≠ .F) {r2 : ℝ}
    (hr : 0 ≤ r2) :
    Tendsto (fun τ : ℂ => ThorRVal 1 (s.g3P p (ofComplex τ)) r2) (comap Complex.im atTop)
      (𝓝 0) := by
  obtain ⟨C, hC, h₂⟩ := s.exists_bound_on_line_one_AB hp
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := comap Complex.im atTop) (f := fun _ => (0 : ℂ)) (a := 0) (b := 1) (μ := volume)
    (F := fun τ : ℂ => fun x : ℝ => s.g3P p (ofComplex τ)
      (ofComplex (((x - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I)) *
        cexp (π * I * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ)))
    (fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · have h' := h.neg
    simpa [ThorRVal] using h'
  · filter_upwards [eventually_cusp_hi] with τ hτ
    exact ((s.continuous_g3P_line_one p hτ.2 (continuous_id.sub continuous_const)).mul
      (by fun_prop)).aestronglyMeasurable
  · filter_upwards [eventually_cusp_hi] with τ hτ
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [norm_mul]
    calc _ ≤ C * 1 := by
          gcongr
          · exact h₂ _ hτ.2 _ (by linarith [hx.1]) (by linarith [hx.2])
          · exact norm_cexp_line_one_le hr
      _ = C := mul_one _
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have h := (s.tendsto_g3P_line_cusp hp (x := x - 1) (by linarith [hx.1])
      (by linarith [hx.2])).mul_const (cexp (π * I * ((x : ℂ) + ((1 : ℝ) : ℂ) * I) * (r2 : ℂ)))
    rw [zero_mul] at h
    exact h

/-- **The `A`/`B` parts of `F` vanish at `i∞`:** for every `x : ℝ⁸`,
`A_hi(τ)(x) → 0` and `B_hi(τ)(x) → 0` as `Im τ → ∞` (uniformly in `Re τ`). -/
private lemma Sector.tendsto_hiP_cusp (s : Sector) {p : Part} (hp : p ≠ .F) (x : E8) :
    Tendsto (fun τ : ℂ => s.hiP p τ x) (comap Complex.im atTop) (𝓝 0) := by
  have hr : 0 ≤ ‖x‖ ^ 2 := by positivity
  have h1 := (s.tendsto_Tvert_cusp hp hr).const_mul
    (cexp (-π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) + cexp (π * I * ((‖x‖ ^ 2 : ℝ) : ℂ)) - 2)
  have h := (((h1.add (s.tendsto_ThorL_cusp hp hr)).add (s.tendsto_ThorR_cusp hp hr)).add
    (s.tendsto_Tup_cusp hp hr)).const_mul (1 / 2 : ℂ)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_cusp_hi] with τ hτ
  rw [s.hiP_apply hp hτ.1 x]
  rfl

/-- **`q`-expansion of the `A`/`B` parts from `q¹`:** for every `x`, above some height `Y₀ ≥ 11/10`
the function `τ ↦ A_hi(τ)(x)` (resp. `B_hi`) is `∑_{n ≥ 1} c_n e^{2πinτ}`, with no constant term. -/
private lemma Sector.exists_hiP_qExpansion (s : Sector) {p : Part} (hp : p ≠ .F) (x : E8) :
    ∃ Y₀ : ℝ, 11 / 10 ≤ Y₀ ∧ ∀ τ : ℍ,
      s.hiP p ((τ : ℂ) + (Y₀ : ℂ) * I) x = ∑' n : Set.Ici 1,
        fourierCoeffAt (fun σ : ℍ => s.hiP p ((σ : ℂ) + (Y₀ : ℂ) * I) x) 2 (by norm_num) n.1 *
          cexp (2 * π * I * (n.1 : ℂ) * (τ : ℂ)) := by
  have hlim := s.tendsto_hiP_cusp hp x
  obtain ⟨Y, -, hY⟩ := ((atTop_basis.comap Complex.im).eventually_iff).mp
    ((tendsto_order.1 hlim.norm).2 1 (by simp))
  set Y₀ := max Y (11 / 10)
  refine ⟨Y₀, le_max_right _ _, fun τ => ?_⟩
  have hY₀ : 0 < Y₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set g : ℍ → ℂ := fun σ => s.hiP p ((σ : ℂ) + (Y₀ : ℂ) * I) x
  have him : ∀ w : ℂ, 0 < w.im → 11 / 10 < (w + (Y₀ : ℂ) * I).im := fun w hw => by
    simp; linarith [le_max_right Y (11 / 10 : ℝ)]
  refine eq_tsum_fourierCoeffAt_of_periodic_vanishing (g := g) ?_ ?_ ?_ ?_ τ
  · intro w hw
    have hw' : 0 < w.im := hw
    have hd := s.differentiableAt_hiP hp (him w hw') 0 x Fin.elim0
    simp only [iteratedFDeriv_zero_apply] at hd
    have hd2 : DifferentiableAt ℂ (fun w' : ℂ => s.hiP p (w' + (Y₀ : ℂ) * I) x) w :=
      DifferentiableAt.comp (g := fun w' => s.hiP p w' x) w hd
        (differentiableAt_id.add_const _)
    refine (hd2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with w' hw'
    simp only [Function.comp_apply, g, UpperHalfPlane.ofComplex_apply_of_im_pos hw',
      UpperHalfPlane.coe_mk]
  · intro σ
    simp only [g, UpperHalfPlane.coe_vadd]
    have h := s.hiP_add_one hp (w := (σ : ℂ) + (Y₀ : ℂ) * I) (him _ σ.im_pos).le
    rw [show (((1 : ℝ) : ℂ) + (σ : ℂ) + (Y₀ : ℂ) * I) = (σ : ℂ) + (Y₀ : ℂ) * I + 1 by
      push_cast; ring, h]
  · refine ⟨1, fun σ _ => (hY ?_).le⟩
    simp only [Set.mem_preimage, Set.mem_Ici, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have := σ.im_pos
    have := le_max_left Y (11 / 10 : ℝ)
    simp only [UpperHalfPlane.coe_im]; linarith
  · have hmap : Tendsto (fun y : ℝ => (1 / 4 : ℂ) + ((y + Y₀ : ℝ) : ℂ) * I) atTop
        (comap Complex.im atTop) := by
      refine tendsto_comap_iff.mpr ?_
      refine (tendsto_atTop_add_const_right _ Y₀ tendsto_id).congr fun y => ?_
      simp
    refine (hlim.comp hmap).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hpos : 0 < ((1 / 4 : ℂ) + (y : ℂ) * I).im := by simpa using hy
    simp only [Function.comp_apply, g, UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    congr 2; push_cast; ring

end CuspVanishing


/-! ### Section 6: assembly of `GeneratingData 8 1` and `CKMRV 8 1`

The last step, kernel-free apart from the `S`-law of `F_s` (`Sector.sLaw_pt`). Its inputs are
bundled as `Sector.Expansion` (Schwartz coefficient families `a_k, b_k` with the Fourier eigen
property, polynomial seminorm growth and the `q`-expansion
`F_s(τ) = Σ_k e(kτ) a_k + Σ_k 2πiτ√(2k) e(kτ) b_k` above height `7/10`) and `Sector.Samples`
(the value and radial-derivative sampling identities of `F_s` at `√(2m)`). From these,
`Sector.generatingData` builds `GeneratingData 8 1 (±1)`; the `functional` field is the `S`-law
of `F_s` transported to the series and continued from `Ω_S` to all of `ℍ` by the identity theorem
(`functional_of_sLaw`). PR #372's `ckmrv_of_generatingData` then gives `CKMRV 8 1`. -/

section Assembly

open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

/-- Holomorphy on `ℍ` of a `q`-series with polynomially bounded coefficients. -/
private lemma differentiableOn_tsum_qExp {α : Set.Ici (1 : ℕ) → ℂ} {C : ℝ} {N : ℕ}
    (hα : ∀ k : Set.Ici (1 : ℕ), ‖α k‖ ≤ C * (k.1 : ℝ) ^ N) :
    DifferentiableOn ℂ (fun τ => ∑' k : Set.Ici (1 : ℕ), qExp τ k.1 * α k) {w : ℂ | 0 < w.im} := by
  intro τ₀ hτ₀
  have hτ₀' : 0 < τ₀.im := hτ₀
  set c := τ₀.im / 2 with hc_def
  have hc : 0 < c := by linarith
  set r := Real.exp (-(2 * π * c)) with hr_def
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0, hr_def, Real.exp_lt_one_iff]
    have := Real.pi_pos; nlinarith
  have hU : IsOpen {w : ℂ | c < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsum : Summable fun k : Set.Ici (1 : ℕ) => C * ((k.1 : ℝ) ^ N * r ^ k.1) :=
    by
    have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N hr1)
      |>.comp_injective (Subtype.val_injective (p := fun k : ℕ => k ∈ Set.Ici 1))
    exact h.mul_left C
  have hd : DifferentiableOn ℂ (fun τ => ∑' k : Set.Ici (1 : ℕ), qExp τ k.1 * α k)
      {w : ℂ | c < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun k => ?_) hU (fun k w hw => ?_)
    · have : Differentiable ℂ fun τ : ℂ => qExp τ k.1 * α k := by
        unfold qExp; fun_prop
      exact this.differentiableOn
    · have hw' : c < w.im := hw
      rw [norm_mul, norm_qExp]
      have hq : Real.exp (-(2 * π * k.1 * w.im)) ≤ r ^ k.1 := by
        rw [hr_def, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
        have := Real.pi_pos
        nlinarith [mul_le_mul_of_nonneg_left hw'.le (mul_nonneg hk0 this.le)]
      calc Real.exp (-(2 * π * k.1 * w.im)) * ‖α k‖ ≤ r ^ k.1 * (C * (k.1 : ℝ) ^ N) :=
            mul_le_mul hq (hα k) (norm_nonneg _) (pow_nonneg hr0 _)
        _ = C * ((k.1 : ℝ) ^ N * r ^ k.1) := by ring
  exact (hd τ₀ (by change c < τ₀.im; linarith)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (by change c < τ₀.im; linarith)))

/-- Pointwise holomorphy on `ℍ` of the generating series `τ ↦ genSeries a b τ x`. -/
private lemma differentiableOn_genSeries_apply (a b : Set.Ici (1 : ℕ) → 𝓢(E8, ℂ))
    (ha : PolySeminormGrowth a) (hb : PolySeminormGrowth b) (x : E8) :
    DifferentiableOn ℂ (fun τ => (∑' k : Set.Ici (1 : ℕ), qExp τ k.1 * a k x) +
      ∑' k : Set.Ici (1 : ℕ), dExp τ k.1 * b k x) {w : ℂ | 0 < w.im} := by
  obtain ⟨Ca, Na, -, hCa⟩ := ha 0 0
  obtain ⟨Cb, Nb, hCb0, hCb⟩ := hb 0 0
  have hA : ∀ k : Set.Ici (1 : ℕ), ‖a k x‖ ≤ Ca * (k.1 : ℝ) ^ Na :=
    fun k => ((a k).norm_le_seminorm ℝ _).trans (hCa k)
  have hβ : ∀ k : Set.Ici (1 : ℕ),
      ‖2 * π * I * (Real.sqrt (2 * (k.1 : ℝ)) : ℂ) * b k x‖ ≤
        (4 * π * Cb) * (k.1 : ℝ) ^ (Nb + 1) := by
    intro k
    have hb' : ‖b k x‖ ≤ Cb * (k.1 : ℝ) ^ Nb := ((b k).norm_le_seminorm ℝ _).trans (hCb k)
    have hs : Real.sqrt (2 * (k.1 : ℝ)) ≤ 2 * (k.1 : ℝ) := by
      have hk : (1 : ℝ) ≤ k.1 := by exact_mod_cast k.2
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) ^ Nb := by positivity
    calc 2 * π * Real.sqrt (2 * (k.1 : ℝ)) * ‖b k x‖ ≤
          2 * π * (2 * (k.1 : ℝ)) * (Cb * (k.1 : ℝ) ^ Nb) := by
          gcongr
      _ = (4 * π * Cb) * (k.1 : ℝ) ^ (Nb + 1) := by ring
  have h1 := differentiableOn_tsum_qExp hA
  have h2 := differentiableOn_tsum_qExp hβ
  have heq : ∀ τ : ℂ, (∑' k : Set.Ici (1 : ℕ), dExp τ k.1 * b k x) =
      τ * ∑' k : Set.Ici (1 : ℕ),
        qExp τ k.1 * (2 * π * I * (Real.sqrt (2 * (k.1 : ℝ)) : ℂ) * b k x) := by
    intro τ
    rw [← tsum_mul_left]
    congr 1; ext k; rw [dExp]; ring
  simp only [heq]
  exact h1.add (differentiableOn_id.mul h2)

/-- **The `functional` field from an `S`-law on an open set.** If the pointwise generating series
`G(τ) = genSeries a b τ x` satisfies the weight-4 `S`-law
`τ⁻⁴ G(-1/τ) = -σ G(τ) + σ e(τ) + τ⁻⁴ e(-1/τ)` (with `e(w) = e^{πiw‖x‖²}`, `σ² = 1`) on a nonempty
open set `Ω ⊆ ℍ`, then on the imaginary axis it satisfies the `functional` identity of
`GeneratingData 8 1 σ`, for every `t > 0`. -/
private lemma functional_of_sLaw (a b : Set.Ici (1 : ℕ) → 𝓢(E8, ℂ))
    (ha : PolySeminormGrowth a) (hb : PolySeminormGrowth b) {σ : ℂ} (hσ : σ ^ 2 = 1)
    (x : E8) {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩ : Ω ⊆ {w : ℂ | 0 < w.im}) {w₀ : ℂ}
    (hw₀ : w₀ ∈ Ω)
    (hS : ∀ w ∈ Ω, ∀ (hw : 0 < w.im) (hw' : 0 < (-w⁻¹).im),
      (w ^ 4)⁻¹ * genSeries a b ha hb (-w⁻¹) hw' x = -σ * genSeries a b ha hb w hw x +
        (σ * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
          (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ))))
    (t : ℝ) (ht : 0 < t) :
    genSeries a b ha hb (I * t) ((im_I_mul_ofReal t).symm ▸ ht) x +
        σ * (t : ℂ) ^ (-((8 : ℕ) : ℂ) / 2) *
          genSeries a b ha hb (I * (t⁻¹ : ℝ)) ((im_I_mul_ofReal t⁻¹).symm ▸ inv_pos.mpr ht) x =
      gaussianSchwartz 8 t ht x +
        σ * (t : ℂ) ^ (-((8 : ℕ) : ℂ) / 2) * gaussianSchwartz 8 t⁻¹ (inv_pos.mpr ht) x := by
  set G : ℂ → ℂ := fun τ => (∑' k : Set.Ici (1 : ℕ), qExp τ k.1 * a k x) +
      ∑' k : Set.Ici (1 : ℕ), dExp τ k.1 * b k x with hG
  have hGe : ∀ (τ : ℂ) (hτ : 0 < τ.im), genSeries a b ha hb τ hτ x = G τ := fun τ hτ => rfl
  let H : Set ℂ := {w : ℂ | 0 < w.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hne : ∀ w ∈ H, w ≠ 0 := fun w hw h => by
    have : (0 : ℝ) < w.im := hw; rw [h, Complex.zero_im] at this; exact lt_irrefl _ this
  have hinvH : ∀ w ∈ H, -w⁻¹ ∈ H := fun w hw => by
    change 0 < (-w⁻¹).im
    have hw' : (0 : ℝ) < w.im := hw
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw' (Complex.normSq_pos.mpr (hne w hw))
  have hGd := differentiableOn_genSeries_apply a b ha hb x
  have hf : DifferentiableOn ℂ (fun w => (w ^ 4)⁻¹ * G (-w⁻¹)) H := by
    intro w hw
    have hw0 := hne w hw
    have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have hinv : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) w := by fun_prop (disch := assumption)
    have h1 : DifferentiableAt ℂ (fun w => G (-w⁻¹)) w :=
      DifferentiableAt.comp (g := G) w ((hGd _ (hinvH w hw)).differentiableAt
        (hHo.mem_nhds (hinvH w hw))) hinv
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (w ^ 4)⁻¹) w := by fun_prop (disch := assumption)
    exact (h2.mul h1).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w => -σ * G w +
      (σ * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) H := by
    intro w hw
    have hw0 := hne w hw
    have hw4 : w ^ 4 ≠ 0 := pow_ne_zero 4 hw0
    have h1 : DifferentiableAt ℂ G w := (hGd w hw).differentiableAt (hHo.mem_nhds hw)
    have h2 : DifferentiableAt ℂ (fun w : ℂ => σ * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ))) w := by
      fun_prop (disch := assumption)
    exact (((differentiableAt_const _).mul h1).add h2).differentiableWithinAt
  have hev : (fun w => (w ^ 4)⁻¹ * G (-w⁻¹)) =ᶠ[𝓝 w₀] (fun w => -σ * G w +
      (σ * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
        (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ)))) := by
    filter_upwards [hΩo.mem_nhds hw₀] with w hw
    have hwH := hΩ hw
    rw [← hGe w hwH, ← hGe (-w⁻¹) (hinvH w hwH)]
    exact hS w hw hwH (hinvH w hwH)
  have ht' : I * (t : ℂ) ∈ H := by change 0 < (I * (t : ℂ)).im; simpa using ht
  have key := (hf.analyticOnNhd hHo).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hHo)
    hHc (hΩ hw₀) hev ht'
  simp only at key
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hinvt : -(I * (t : ℂ))⁻¹ = I * ((t⁻¹ : ℝ) : ℂ) := by
    push_cast; field_simp; rw [Complex.I_sq]
  have hpow : (I * (t : ℂ)) ^ 4 = (t : ℂ) ^ 4 := by
    have hI4 : I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [mul_pow, hI4, one_mul]
  have hcpow : (t : ℂ) ^ (-((8 : ℕ) : ℂ) / 2) = ((t : ℂ) ^ 4)⁻¹ := by
    rw [show -((8 : ℕ) : ℂ) / 2 = ((-4 : ℤ) : ℂ) by push_cast; norm_num, cpow_intCast,
      zpow_neg, zpow_ofNat]
  have hg1 : cexp (π * I * (I * (t : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) = gaussianSchwartz 8 t ht x := by
    rw [gaussianSchwartz_apply]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hg2 : cexp (π * I * (I * ((t⁻¹ : ℝ) : ℂ)) * ((‖x‖ ^ 2 : ℝ) : ℂ)) =
      gaussianSchwartz 8 t⁻¹ (inv_pos.mpr ht) x := by
    rw [gaussianSchwartz_apply]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hinvt, hpow, hg1, hg2] at key
  rw [hGe, hGe, hcpow]
  linear_combination σ * key - (G (I * t) - gaussianSchwartz 8 t ht x) * hσ

/-- Inputs from the coefficient construction: Schwartz coefficient families of `F_s` with the
Fourier eigen property, polynomial seminorm growth and the `q`-expansion of `F_s` above height
`7/10`. -/
private structure Sector.Expansion (s : Sector) where
  /-- The value family `a_k`. -/
  a : Set.Ici (1 : ℕ) → RadialSchwartz 8
  /-- The derivative family `b_k`. -/
  b : Set.Ici (1 : ℕ) → RadialSchwartz 8
  fourier_a : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (a k).1 = s.sign • (a k).1
  fourier_b : ∀ k, FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (b k).1 = s.sign • (b k).1
  poly_a : PolySeminormGrowth (fun k => (a k).1)
  poly_b : PolySeminormGrowth (fun k => (b k).1)
  /-- The `q`-expansion of `F_s`. -/
  expansion : ∀ (τ : ℂ) (hτ : 0 < τ.im), 7 / 10 < τ.im →
    genSeries (fun k => (a k).1) (fun k => (b k).1) poly_a poly_b τ hτ = s.globF τ

/-- Inputs from the sampling analysis: `F_s(τ)` takes the Gaussian's value `e^{2πimτ}` and radial
derivative `2πiτ√(2m) e^{2πimτ}` at `√(2m)`, `m ≥ 1`, above some height. -/
private structure Sector.Samples (s : Sector) where
  /-- The height above which the sampling identities hold. -/
  height : ℝ
  eval : ∀ τ : ℂ, height < τ.im → ∀ m : Set.Ici (1 : ℕ),
    s.globF τ (realIncl (Real.sqrt (2 * (m.1 : ℝ)))) = qExp τ m.1
  deriv : ∀ τ : ℂ, height < τ.im → ∀ m : Set.Ici (1 : ℕ),
    deriv ((s.globF τ) ∘ realIncl) (Real.sqrt (2 * (m.1 : ℝ))) = dExp τ m.1

/-- The `S`-law of `F_s` on `Ω_S`, transported to the generating series by the `q`-expansion. -/
private lemma Sector.Expansion.sLaw (s : Sector) (X : s.Expansion) (x : E8) :
    ∀ w ∈ omegaS, ∀ (hw : 0 < w.im) (hw' : 0 < (-w⁻¹).im),
      (w ^ 4)⁻¹ * genSeries (fun k => (X.a k).1) (fun k => (X.b k).1) X.poly_a X.poly_b
          (-w⁻¹) hw' x =
        -s.sign * genSeries (fun k => (X.a k).1) (fun k => (X.b k).1) X.poly_a X.poly_b w hw x +
          (s.sign * cexp (π * I * w * ((‖x‖ ^ 2 : ℝ) : ℂ)) +
            (w ^ 4)⁻¹ * cexp (π * I * (-w⁻¹) * ((‖x‖ ^ 2 : ℝ) : ℂ))) := by
  intro w hw hw0 hw0'
  obtain ⟨h1, h2⟩ := mem_omegaS.mp hw
  rw [X.expansion w hw0 h1, X.expansion (-w⁻¹) hw0' h2]
  exact s.sLaw_pt hw x

/-- **`GeneratingData 8 1 (±1)` from the expansion and sampling inputs.** -/
private def Sector.generatingData (s : Sector) (X : s.Expansion) (S : s.Samples) :
    GeneratingData 8 1 s.sign where
  a := X.a
  b := X.b
  fourier_a := X.fourier_a
  fourier_b := X.fourier_b
  poly_a := X.poly_a
  poly_b := X.poly_b
  height := max S.height (7 / 10)
  sample_eval τ hτ hh m := by
    rw [X.expansion τ hτ (lt_of_le_of_lt (le_max_right _ _) hh)]
    exact S.eval τ (lt_of_le_of_lt (le_max_left _ _) hh) m
  sample_deriv τ hτ hh m := by
    rw [X.expansion τ hτ (lt_of_le_of_lt (le_max_right _ _) hh)]
    exact S.deriv τ (lt_of_le_of_lt (le_max_left _ _) hh) m
  functional t ht x := by
    have hI : I ∈ omegaS := mem_omegaS.mpr ⟨by simp; norm_num, by simp; norm_num⟩
    exact functional_of_sLaw _ _ X.poly_a X.poly_b s.sign_sq x
      ((isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball)
      (fun w hw => by have := (mem_omegaS.mp hw).1; change (0 : ℝ) < w.im; linarith) hI
      (X.sLaw s x) t ht

@[expose] public section

/-- **CKMRV in dimension 8 from generating data.** `+1` and `-1` generating data on `ℝ⁸`
sampled from `k₀ = 1` give `CKMRV 8 1`. -/
theorem ckmrv_dimEight_of_generatingData (Dpos : GeneratingData 8 1 1)
    (Dneg : GeneratingData 8 1 (-1)) : CKMRV 8 1 :=
  ckmrv_of_generatingData le_rfl Dpos Dneg

end

/-- **CKMRV in dimension 8 from the per-sector inputs**: the coefficient expansion and the sampling
identities of `F_+` and `F_-`. What is left for `ckmrv_dimEight` is to construct these four. -/
private theorem ckmrv_dimEight_of_inputs (Xp : Sector.plus.Expansion) (Sp : Sector.plus.Samples)
    (Xm : Sector.minus.Expansion) (Sm : Sector.minus.Samples) : CKMRV 8 1 :=
  ckmrv_dimEight_of_generatingData (Sector.plus.generatingData Xp Sp)
    (Sector.minus.generatingData Xm Sm)

end Assembly

/-! ### Section 6B: the expansion inputs `Sector.Expansion` from the coefficients `hiCoef`

`a_k = hiCoef A k` and `b_k = (2√(2k))⁻¹ hiCoef B k`. For each `x`, the cusp `q`-expansion of
Section 5N gives `hiP p τ x = Σ_k q^k hiCoef p k x` high up (Cauchy height invariance moves its
coefficients to height `4`), so `F_s = A + πiτ B` matches the generating series there, and the
identity theorem extends this to all of `Im τ > 7/10`. -/

section ExpansionBuild

open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

/-- The Fourier coefficient of `τ ↦ hiP p τ x` on `[0, 1] + iH` does not depend on `H > 11/10`;
at `H = 4` it is `hiCoef p n x`. -/
private lemma Sector.hiP_coeff_height (s : Sector) {p : Part} (hp : p ≠ .F) (x : E8) (n : ℕ)
    {H : ℝ} (hH : 11 / 10 < H) :
    ∫ t in (0 : ℝ)..1, s.hiP p ((t : ℂ) + I * H) x * cexp (-2 * π * I * (n : ℂ) * ((t : ℂ) + I * H))
      = s.hiCoef p n x := by
  set c : ℝ := 11 / 10 with hc
  set g : ℍ → ℂ := fun σ => s.hiP p ((σ : ℂ) + (c : ℂ) * I) x with hg
  have hdiff : DifferentiableOn ℂ (g ∘ ofComplex) upperHalfPlaneSet := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hd := s.differentiableAt_hiP hp (w₀ := w + (c : ℂ) * I) (by simp [hc]; linarith) 0 x
      Fin.elim0
    simp only [iteratedFDeriv_zero_apply] at hd
    have hd2 : DifferentiableAt ℂ (fun w' : ℂ => s.hiP p (w' + (c : ℂ) * I) x) w :=
      DifferentiableAt.comp (g := fun w' => s.hiP p w' x) w hd (differentiableAt_id.add_const _)
    refine (hd2.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with w' hw'
    simp only [Function.comp_apply, g, UpperHalfPlane.ofComplex_apply_of_im_pos hw',
      UpperHalfPlane.coe_mk]
  have hper : ∀ σ : ℍ, g ((1 : ℝ) +ᵥ σ) = g σ := by
    intro σ
    simp only [g, UpperHalfPlane.coe_vadd]
    have h := s.hiP_add_one hp (w := (σ : ℂ) + (c : ℂ) * I)
      (by have := σ.im_pos; simp [hc]; linarith)
    rw [show (((1 : ℝ) : ℂ) + (σ : ℂ) + (c : ℂ) * I) = (σ : ℂ) + (c : ℂ) * I + 1 by
      push_cast; ring, h]
  -- `K(H) = e^{-2πin·ic} · fourierCoeffAt g (H - c)`
  have hK : ∀ {H : ℝ} (hH : c < H),
      ∫ t in (0 : ℝ)..1, s.hiP p ((t : ℂ) + I * H) x *
          cexp (-2 * π * I * (n : ℂ) * ((t : ℂ) + I * H)) =
        fourierCoeffAt g (H - c) (by linarith) n * cexp (-2 * π * I * (n : ℂ) * (I * c)) := by
    intro H hH
    unfold fourierCoeffAt
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [g]
    rw [mul_assoc ((s.hiP p _) x), ← Complex.exp_add]
    congr 2
    · push_cast; ring_nf
    · push_cast; ring
  rw [hK hH, fourierCoeffAt_eq_of_periodic hdiff hper (by linarith) (Y₂ := 4 - c)
    (by norm_num [hc]), ← hK (H := 4) (by norm_num [hc]), s.hiCoef_apply hp,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  simp only [coefW]; push_cast; ring

/-- **The `q`-expansion of the `A`/`B` parts with coefficients `hiCoef`**, pointwise in `x`,
above a height depending on `x`. -/
private lemma Sector.hiP_eq_tsum_hiCoef (s : Sector) {p : Part} (hp : p ≠ .F) (x : E8) :
    ∃ Y₀ : ℝ, 11 / 10 ≤ Y₀ ∧ ∀ τ : ℂ, Y₀ < τ.im →
      s.hiP p τ x = ∑' n : Set.Ici 1, qExp τ n.1 * s.hiCoef p n.1 x := by
  obtain ⟨Y₀, hY₀, hexp⟩ := s.exists_hiP_qExpansion hp x
  refine ⟨Y₀, hY₀, fun τ hτ => ?_⟩
  have hpos : 0 < (τ - (Y₀ : ℂ) * I).im := by simp; linarith
  have h := hexp ⟨τ - (Y₀ : ℂ) * I, hpos⟩
  simp only [sub_add_cancel] at h
  rw [h]
  refine tsum_congr fun n => ?_
  have hc : fourierCoeffAt (fun σ : ℍ => s.hiP p ((σ : ℂ) + (Y₀ : ℂ) * I) x) 2 (by norm_num) n.1 =
      s.hiCoef p n.1 x * cexp (-2 * π * (n.1 : ℂ) * Y₀) := by
    rw [← s.hiP_coeff_height hp x n.1 (H := 2 + Y₀) (by linarith), fourierCoeffAt,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_assoc ((s.hiP p _) x), ← Complex.exp_add]
    congr 2
    · push_cast; ring_nf
    · push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hc, qExp, mul_comm (cexp _) (s.hiCoef p n.1 x), mul_assoc, ← Complex.exp_add]
  congr 2
  ring_nf; rw [Complex.I_sq]; ring

/-- The derivative coefficients `b_k = (2√(2k))⁻¹ β_k`, with `β_k = hiCoef B k`. -/
private noncomputable def Sector.coefB (s : Sector) (k : ℕ) : 𝓢(E8, ℂ) :=
  (2 * Real.sqrt (2 * (k : ℝ)))⁻¹ • s.hiCoef .B k

private lemma Sector.coefB_apply (s : Sector) (k : ℕ) (x : E8) :
    s.coefB k x = ((2 * Real.sqrt (2 * (k : ℝ)))⁻¹ : ℝ) * s.hiCoef .B k x := by
  simp only [Sector.coefB, smul_apply, Complex.real_smul]

private lemma Sector.coefB_radial (s : Sector) (k : ℕ) : Radial (s.coefB k) := by
  intro e e' he
  rw [s.coefB_apply, s.coefB_apply, s.hiCoef_radial (by decide) k e e' he]

private lemma Sector.fourier_coefB (s : Sector) (k : ℕ) :
    FourierTransform.fourierCLM ℂ (𝓢(E8, ℂ)) (s.coefB k) = s.sign • s.coefB k := by
  ext ξ
  have h := congrArg (fun f : 𝓢(E8, ℂ) => f ξ) (s.fourier_hiCoef (p := .B) (by decide) k)
  simp only [smul_apply, smul_eq_mul] at h
  rw [Sector.coefB, ← Complex.coe_smul, map_smul, smul_apply, h, smul_apply, smul_apply]
  simp only [smul_eq_mul]
  ring

private lemma Sector.coefB_polyGrowth (s : Sector) :
    PolySeminormGrowth (fun k : Set.Ici 1 => s.coefB k.1) := by
  intro pw q
  obtain ⟨C, N, hC, h⟩ := s.hiCoef_polyGrowth (p := .B) (by decide) pw q
  refine ⟨C, N, hC, fun k => ?_⟩
  have hk : (1 : ℝ) ≤ k.1 := by exact_mod_cast k.2
  have hs : 1 ≤ Real.sqrt (2 * (k.1 : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
  have hr0 : 0 ≤ (2 * Real.sqrt (2 * (k.1 : ℝ)))⁻¹ := by positivity
  have hr1 : (2 * Real.sqrt (2 * (k.1 : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  simp only [Sector.coefB]
  rw [map_smul_eq_mul, Real.norm_of_nonneg hr0]
  calc (2 * Real.sqrt (2 * (k.1 : ℝ)))⁻¹ * SchwartzMap.seminorm ℝ pw q (s.hiCoef .B k.1)
      ≤ 1 * SchwartzMap.seminorm ℝ pw q (s.hiCoef .B k.1) :=
        mul_le_mul_of_nonneg_right hr1 (apply_nonneg _ _)
    _ ≤ C * (k.1 : ℝ) ^ N := by rw [one_mul]; exact h k

/-- `F_s = A + πiτ B` as a `q`-series in the coefficients, pointwise and high enough. -/
private lemma Sector.globF_eq_tsum (s : Sector) (x : E8) :
    ∃ Y : ℝ, ∀ τ : ℂ, Y < τ.im →
      s.globF τ x = (∑' n : Set.Ici 1, qExp τ n.1 * s.hiCoef .A n.1 x) +
        π * I * τ * ∑' n : Set.Ici 1, qExp τ n.1 * s.hiCoef .B n.1 x := by
  obtain ⟨YA, hYA, hA⟩ := s.hiP_eq_tsum_hiCoef (p := .A) (by decide) x
  obtain ⟨YB, -, hB⟩ := s.hiP_eq_tsum_hiCoef (p := .B) (by decide) x
  refine ⟨max YA YB, fun τ hτ => ?_⟩
  have h1 : YA < τ.im := lt_of_le_of_lt (le_max_left _ _) hτ
  have h2 : YB < τ.im := lt_of_le_of_lt (le_max_right _ _) hτ
  rw [s.globF_eq_hiF (by linarith), Sector.hiF, add_apply, smul_apply,
    smul_eq_mul, hA τ h1, hB τ h2]

/-- **The `q`-expansion field**: the generating series of `(hiCoef A, coefB)` is `F_s` on
`Im τ > 7/10`. -/
private lemma Sector.genSeries_eq_globF (s : Sector) (τ : ℂ) (hτ : 0 < τ.im)
    (him : 7 / 10 < τ.im) :
    genSeries (fun k : Set.Ici 1 => s.hiCoef .A k.1) (fun k : Set.Ici 1 => s.coefB k.1)
      (s.hiCoef_polyGrowth (by decide)) s.coefB_polyGrowth τ hτ = s.globF τ := by
  ext x
  rw [genSeries_apply]
  obtain ⟨Y, hY⟩ := s.globF_eq_tsum x
  set U : Set ℂ := {w : ℂ | 7 / 10 < w.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt (7 / 10)).isPreconnected
  have hf : DifferentiableOn ℂ (fun w => (∑' k : Set.Ici 1, qExp w k.1 * s.hiCoef .A k.1 x) +
      ∑' k : Set.Ici 1, dExp w k.1 * s.coefB k.1 x) U :=
    (differentiableOn_genSeries_apply _ _ (s.hiCoef_polyGrowth (by decide))
      s.coefB_polyGrowth x).mono fun w hw => by
        change (0 : ℝ) < w.im; have : 7 / 10 < w.im := hw; linarith
  have hg : DifferentiableOn ℂ (fun w => s.globF w x) U := by
    intro w hw
    have h := s.schwartzHoloAt_globF hw 0 x Fin.elim0
    simp only [iteratedFDeriv_zero_apply] at h
    exact h.differentiableWithinAt
  set w₀ : ℂ := ((max Y 1 + 1 : ℝ) : ℂ) * I with hw₀
  have hw₀im : w₀.im = max Y 1 + 1 := by simp [hw₀]
  have hw₀U : w₀ ∈ U := by
    change 7 / 10 < w₀.im; rw [hw₀im]; linarith [le_max_right Y 1]
  have hev : (fun w => (∑' k : Set.Ici 1, qExp w k.1 * s.hiCoef .A k.1 x) +
      ∑' k : Set.Ici 1, dExp w k.1 * s.coefB k.1 x) =ᶠ[𝓝 w₀] (fun w => s.globF w x) := by
    have hopen : IsOpen {w : ℂ | Y < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds (show Y < w₀.im by rw [hw₀im]; linarith [le_max_left Y 1])]
      with w hw
    rw [hY w hw, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k => ?_
    have hk : (1 : ℝ) ≤ k.1 := by exact_mod_cast k.2
    have hs : Real.sqrt (2 * (k.1 : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hs' : ((Real.sqrt (2 * (k.1 : ℝ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    rw [s.coefB_apply, dExp]
    push_cast
    field_simp
  exact (hf.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hUo) hUc
    hw₀U hev him

/-- **`Sector.Expansion` for each sector**, from the coefficients of Section 6A and the cusp
`q`-expansion of Section 5N. -/
private noncomputable def Sector.expansionData (s : Sector) : s.Expansion where
  a k := ⟨s.hiCoef .A k.1, s.hiCoef_radial (p := .A) (by decide) k.1⟩
  b k := ⟨s.coefB k.1, s.coefB_radial k.1⟩
  fourier_a k := s.fourier_hiCoef (p := .A) (by decide) k.1
  fourier_b k := s.fourier_coefB k.1
  poly_a := s.hiCoef_polyGrowth (p := .A) (by decide)
  poly_b := s.coefB_polyGrowth
  expansion τ hτ him := s.genSeries_eq_globF τ hτ him

/-- **CKMRV in dimension 8 from the sampling identities alone.** The expansion inputs are now
built; what is left for `ckmrv_dimEight` is `Sector.Samples` for both sectors. -/
private theorem ckmrv_dimEight_of_samples (Sp : Sector.plus.Samples)
    (Sm : Sector.minus.Samples) : CKMRV 8 1 :=
  ckmrv_dimEight_of_inputs Sector.plus.expansionData Sp Sector.minus.expansionData Sm

end ExpansionBuild

/-! ### Section 6C: the sampling inputs and `CKMRV 8 1` -/

section SamplesBuild

open MathlibExt.Analysis.Fourier.CKMRVGeneratingSeries

/-- **`Sector.Samples` for each sector**, from the sample identities of Section 4G
(height `11/10`). -/
private noncomputable def Sector.samplesData (s : Sector) : s.Samples where
  height := 11 / 10
  eval τ hτ m := by rw [qExp]; exact s.globF_sample_eval hτ m.2
  deriv τ hτ m := by rw [dExp, qExp]; exact s.globF_sample_deriv hτ m.2

end SamplesBuild

@[expose] public section

/-- **CKMRV in dimension 8** (Cohn–Kumar–Miller–Radchenko–Viazovska): on `ℝ⁸` the map sending a
radial Schwartz function `f` to the values and radial derivatives of `f` and `𝓕 f` at the radii
`√(2m)`, `m ≥ 1`, is a bijection onto rapidly decreasing sample data. -/
theorem ckmrv_dimEight : CKMRV 8 1 :=
  ckmrv_dimEight_of_samples Sector.plus.samplesData Sector.minus.samplesData

end

end MathlibExt.Analysis.Fourier.CKMRVDimEight
