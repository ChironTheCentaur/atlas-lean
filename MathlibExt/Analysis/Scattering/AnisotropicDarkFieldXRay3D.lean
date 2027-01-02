/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D
public import MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
public import MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Anisotropic dark-field X-ray tomography: Fokker–Planck haze, 3D TRT stability & curved bridge

Vesuvius Track B module PR-V3 (`AnisotropicDarkFieldXRay3D`). Extends
`XRayPhaseContrastTIETomography3D` from coherent single-material Paganin/TIE propagation to
anisotropic small-angle X-ray scattering (SAXS) decoherence governed by the paraxial X-ray
Fokker–Planck equation, and couples the recovered diffusion tensor to the 3D symmetric 2-tensor
Transverse Ray Transform (TRT) and curved outer-shell 2-tensor stability.

## Main results

1. **Anisotropic Fokker–Planck multiplier & optimal distance (`Section FokkerPlanck`)**:
   Gaussian visibility damping `darkFieldDamp z D ξ = exp(-4 π² z² ⟨D ξ, ξ⟩)` multiplies
   `paganinMult z δ μ ξ`. Coherent `paganinFilter` incurs exact frequency bias
   `(1 - darkFieldDamp z D ξ) * ‖Ahat ξ‖` (`paganinFilter_anisoFP_bias`), strictly growing with `z`.
   The edge-contrast gain `phaseContrastGain c q z = c * z * exp(-4 π² q z²)` attains its unique
   strict global maximum on `(0, ∞)` at `optPropDist q = (√(8 π² q))⁻¹`
   (`phaseContrastGain_lt_opt`, `phaseContrastGain_le_opt`, `deriv_phaseContrastGain_opt_eq_zero`).
2. **Two-distance separation & tensor stability (`Section TwoDistance`)**:
   Spectra at `0 ≤ z₁ < z₂` recover both `quadForm2 D ξ` (`twoDistQuadEst_exact`) and the de-hazed
   contact spectrum `Ahat ξ` (`twoDistContactEst_exact`), with log-amplitude stability
   `2 η / (4 π² (z₂² - z₁²))` (`twoDistQuadEst_stability`) and 3-direction symmetric `2 × 2`
   Frobenius stability with explicit constant `10` (`twoDistTensorEst_frobenius_sq_stability`).
3. **3D Transverse Ray Transform (TRT) stability & injectivity (`Section TRT3D`)**:
   For continuous compactly supported symmetric 3D 2-tensor fields, the slab Fourier slice equals
   `∑ i j, 𝓕 (D i j) ξ * s i * s j` (`trt3D_fourier_slice`). Six-probe polarization gives pointwise
   and global `L²` stability with constant `5` (`trt3D_fourier_pointwise_stability`,
   `trt3D_L2_stability`) and complete injectivity (`trt3D_injective`).
4. **Single-axis scroll-CT obstruction (`Section SingleAxisObstruction`)**:
   Exhibits an explicit nonzero, continuous, compactly supported symmetric Airy stress tensor
   `airyKernel3D` (`airyKernel3D 0 0 0 = -6`) in the kernel of the single-axis TRT for all rays
   `θ ⊥ e₃` and all transverse sensitivities `s ⊥ θ` (`single_axis_trt_nontrivial_kernel`).
5. **Curved outer-shell dark-field bridge (`Section CurvedOuterShellBridge`)**:
   Proves the orthonormal-frame trace identity `D u₁ u₁ + D u₂ u₂ = tr(D) - D θ θ`
   (`transverse_trace_identity_3D`) and connects trace-free unpolarized dark-field integrals to
   `CurvedHerglotzOuterShellTensorStability3D.outer_shell_sym2Tensor_bandlimited_stability_3D`
   (`unpolarized_darkfield_outer_shell_holder_stability`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.AnisotropicDarkFieldXRay3D

open MeasureTheory Set Real Filter Topology
open scoped FourierTransform RealInnerProductSpace
open MathlibExt.Analysis.Scattering.XRayPhaseContrastTIETomography3D
  (R2 eb paganinMult paganinFilter paganinMult_pos)
open MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D
  (E3 xray fourier_eq_slab_xray exists_unit_perp eq_of_fourier_eq)
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
  (memLp_two_fourier integral_norm_sq_fourier_eq)
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  (sym2TensorXRayIntegral)
open MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D
  (outer_shell_sym2Tensor_bandlimited_stability_3D)
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound (radialLen)
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  (AdmissibleRadialCurve radialBdryDist)
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D (IsC2SimpleHerglotzRadial)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)

private theorem abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-! ## Section 1: Anisotropic X-ray Fokker–Planck multiplier & optimal distance `z*` -/

section FokkerPlanck

/-- Quadratic form `⟨D ξ, ξ⟩ = ∑ᵢⱼ Dᵢⱼ ξᵢ ξⱼ` of a projected `2 × 2` diffusion tensor on `R2`. -/
def quadForm2 (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, D i j * ξ i * ξ j

theorem quadForm2_zero (D : Matrix (Fin 2) (Fin 2) ℝ) : quadForm2 D 0 = 0 := by
  simp [quadForm2]

theorem quadForm2_expand (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) :
    quadForm2 D ξ =
      D 0 0 * ξ 0 ^ 2 + (D 0 1 + D 1 0) * ξ 0 * ξ 1 + D 1 1 * ξ 1 ^ 2 := by
  simp only [quadForm2, Fin.sum_univ_two]
  ring

theorem quadForm2_eb (D : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    quadForm2 D (eb i) = D i i := by
  rw [quadForm2_expand]
  fin_cases i <;> simp [eb]

/-- Canonical diagonal unit direction `(e₀ + e₁) / √2` in the detector plane `R2`. -/
noncomputable def diagDir2 : R2 := (Real.sqrt 2)⁻¹ • (eb 0 + eb 1)

theorem norm_diagDir2 : ‖diagDir2‖ = 1 := by
  have h0 : diagDir2 0 = (Real.sqrt 2)⁻¹ := by simp [diagDir2, eb]
  have h1 : diagDir2 1 = (Real.sqrt 2)⁻¹ := by simp [diagDir2, eb]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, h0, h1, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem quadForm2_diagDir2 {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm) :
    quadForm2 D diagDir2 = (D 0 0 + 2 * D 0 1 + D 1 1) / 2 := by
  rw [quadForm2_expand]
  have h0 : diagDir2 0 = (Real.sqrt 2)⁻¹ := by simp [diagDir2, eb]
  have h1 : diagDir2 1 = (Real.sqrt 2)⁻¹ := by simp [diagDir2, eb]
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h0, h1, hD.apply 0 1, mul_assoc (D 0 1 + D 0 1), ← sq, hsq]
  ring

/-- Gaussian Fourier-space dark-field visibility damping `exp(-4 π² z² ⟨D ξ, ξ⟩)`. -/
noncomputable def darkFieldDamp (z : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) : ℝ :=
  Real.exp (-4 * π ^ 2 * z ^ 2 * quadForm2 D ξ)

/-- Anisotropic X-ray Fokker–Planck Fourier multiplier extending `paganinMult`. -/
noncomputable def anisoFPMult (z δ μ : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) : ℝ :=
  darkFieldDamp z D ξ * paganinMult z δ μ ξ

/-- Small-`z` linearized Fokker–Planck multiplier `1 + 4 π² ((z δ / μ) ‖ξ‖² - z² ⟨D ξ, ξ⟩)`. -/
noncomputable def linAnisoFPMult (z δ μ : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) : ℝ :=
  paganinMult z δ μ ξ - 4 * π ^ 2 * z ^ 2 * quadForm2 D ξ

theorem darkFieldDamp_pos (z : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) :
    0 < darkFieldDamp z D ξ := Real.exp_pos _

theorem darkFieldDamp_le_one {z : ℝ} {D : Matrix (Fin 2) (Fin 2) ℝ} {ξ : R2}
    (hq : 0 ≤ quadForm2 D ξ) : darkFieldDamp z D ξ ≤ 1 := by
  rw [darkFieldDamp, Real.exp_le_one_iff]
  have h : 0 ≤ 4 * π ^ 2 * z ^ 2 * quadForm2 D ξ := by positivity
  linarith

theorem anisoFPMult_pos {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (ξ : R2) : 0 < anisoFPMult z δ μ D ξ :=
  mul_pos (darkFieldDamp_pos z D ξ) (paganinMult_pos hz hδ hμ ξ)

theorem anisoFPMult_zero_tensor (z δ μ : ℝ) (ξ : R2) :
    anisoFPMult z δ μ 0 ξ = paganinMult z δ μ ξ := by
  simp [anisoFPMult, darkFieldDamp, quadForm2]

/-- Coherent Paganin filtering of anisotropic Fokker–Planck data leaves the Gaussian dark-field
damping factor uncompensated. -/
theorem paganinFilter_anisoFP_apply {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (Ahat : R2 → ℂ) (ξ : R2) :
    paganinFilter z δ μ (fun η => (anisoFPMult z δ μ D η : ℂ) * Ahat η) ξ =
      (darkFieldDamp z D ξ : ℂ) * Ahat ξ := by
  have hp : (paganinMult z δ μ ξ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (paganinMult_pos hz hδ hμ ξ).ne'
  simp only [paganinFilter, anisoFPMult, Complex.ofReal_mul]
  rw [mul_assoc, mul_comm (paganinMult z δ μ ξ : ℂ) (Ahat ξ), ← mul_assoc,
    mul_div_cancel_right₀ _ hp]

/-- Exact frequency-wise bias of naive coherent Paganin retrieval under dark-field decoherence. -/
theorem paganinFilter_anisoFP_bias {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    {D : Matrix (Fin 2) (Fin 2) ℝ} (Ahat : R2 → ℂ) {ξ : R2} (hq : 0 ≤ quadForm2 D ξ) :
    ‖paganinFilter z δ μ (fun η => (anisoFPMult z δ μ D η : ℂ) * Ahat η) ξ - Ahat ξ‖ =
      (1 - darkFieldDamp z D ξ) * ‖Ahat ξ‖ := by
  rw [paganinFilter_anisoFP_apply hz hδ hμ]
  have hsub : (darkFieldDamp z D ξ : ℂ) * Ahat ξ - Ahat ξ =
      ((darkFieldDamp z D ξ - 1 : ℝ) : ℂ) * Ahat ξ := by push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.2 (darkFieldDamp_le_one hq)), neg_sub]

/-- Under positive directional scattering `⟨D ξ, ξ⟩ > 0`, coherent Paganin retrieval bias strictly
increases with propagation distance `z`. -/
theorem paganinFilter_anisoFP_bias_strictMono_z {z₁ z₂ δ μ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) {D : Matrix (Fin 2) (Fin 2) ℝ} {Ahat : R2 → ℂ} {ξ : R2}
    (hq : 0 < quadForm2 D ξ) (hA : Ahat ξ ≠ 0) :
    ‖paganinFilter z₁ δ μ (fun η => (anisoFPMult z₁ δ μ D η : ℂ) * Ahat η) ξ - Ahat ξ‖ <
      ‖paganinFilter z₂ δ μ (fun η => (anisoFPMult z₂ δ μ D η : ℂ) * Ahat η) ξ - Ahat ξ‖ := by
  have hz₂ : 0 ≤ z₂ := hz₁.trans hz₁₂.le
  rw [paganinFilter_anisoFP_bias hz₁ hδ hμ Ahat hq.le,
    paganinFilter_anisoFP_bias hz₂ hδ hμ Ahat hq.le]
  refine mul_lt_mul_of_pos_right (sub_lt_sub_left ?_ 1) (norm_pos_iff.2 hA)
  rw [darkFieldDamp, darkFieldDamp, Real.exp_lt_exp]
  have hpi : 0 < π := Real.pi_pos
  have hcoeff : 0 < 4 * π ^ 2 * quadForm2 D ξ := by positivity
  have hsq : z₁ ^ 2 < z₂ ^ 2 := by nlinarith
  nlinarith

/-- Edge phase-contrast SNR gain `c * z * exp(-4 π² q z²)` under dark-field decoherence `q`. -/
noncomputable def phaseContrastGain (c q z : ℝ) : ℝ :=
  c * z * Real.exp (-4 * π ^ 2 * q * z ^ 2)

/-- Optimal propagation distance `z* = (√(8 π² q))⁻¹` balancing phase contrast against SAXS haze. -/
noncomputable def optPropDist (q : ℝ) : ℝ := (Real.sqrt (8 * π ^ 2 * q))⁻¹

theorem optPropDist_pos {q : ℝ} (hq : 0 < q) : 0 < optPropDist q := by
  have hpi : 0 < π := Real.pi_pos
  rw [optPropDist]
  positivity

theorem sq_optPropDist {q : ℝ} (hq : 0 < q) : optPropDist q ^ 2 = (8 * π ^ 2 * q)⁻¹ := by
  have hpi : 0 < π := Real.pi_pos
  rw [optPropDist, inv_pow, Real.sq_sqrt (by positivity)]

/-- **Strict global optimality of `z*`**: for `c > 0` and `q > 0`, `phaseContrastGain c q` attains
its unique strict global maximum on `(0, ∞)` at `optPropDist q = (√(8 π² q))⁻¹`. -/
theorem phaseContrastGain_lt_opt {c q z : ℝ} (hc : 0 < c) (hq : 0 < q) (hz : 0 < z)
    (hne : z ≠ optPropDist q) :
    phaseContrastGain c q z < phaseContrastGain c q (optPropDist q) := by
  set z₀ := optPropDist q
  have hz₀ : 0 < z₀ := optPropDist_pos hq
  have hpi : 0 < π := Real.pi_pos
  have h8 : 8 * π ^ 2 * q * z₀ ^ 2 = 1 := by
    rw [sq_optPropDist hq, mul_inv_cancel₀ (by positivity)]
  set u := z / z₀
  have hu_pos : 0 < u := div_pos hz hz₀
  have hu_ne : u ≠ 1 := fun h => hne ((div_eq_one_iff_eq hz₀.ne').1 h)
  have hu2_ne : u ^ 2 - 1 ≠ 0 := fun h => hu_ne (by nlinarith)
  have hu_bound : u ^ 2 * Real.exp (-u ^ 2) < Real.exp (-1) := by
    have h1 : u ^ 2 < Real.exp (u ^ 2 - 1) := by linarith [Real.add_one_lt_exp hu2_ne]
    have h := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-u ^ 2))
    rw [← Real.exp_add] at h
    simpa only [show u ^ 2 - 1 + -u ^ 2 = -1 by ring] using h
  have hzu : z = u * z₀ := (div_mul_cancel₀ z hz₀.ne').symm
  have hlhs_sq : (z * Real.exp (-4 * π ^ 2 * q * z ^ 2)) ^ 2 =
      z₀ ^ 2 * (u ^ 2 * Real.exp (-u ^ 2)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, hzu, mul_pow]
    have harg : -4 * π ^ 2 * q * (u ^ 2 * z₀ ^ 2) + -4 * π ^ 2 * q * (u ^ 2 * z₀ ^ 2) =
        -u ^ 2 := by
      calc -4 * π ^ 2 * q * (u ^ 2 * z₀ ^ 2) + -4 * π ^ 2 * q * (u ^ 2 * z₀ ^ 2)
          = -u ^ 2 * (8 * π ^ 2 * q * z₀ ^ 2) := by ring
        _ = -u ^ 2 := by rw [h8, mul_one]
    rw [harg]
    ring
  have hrhs_sq : (z₀ * Real.exp (-4 * π ^ 2 * q * z₀ ^ 2)) ^ 2 = z₀ ^ 2 * Real.exp (-1) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -4 * π ^ 2 * q * z₀ ^ 2 + -4 * π ^ 2 * q * z₀ ^ 2 = -1 by linarith]
  have hsq_lt : (z * Real.exp (-4 * π ^ 2 * q * z ^ 2)) ^ 2 <
      (z₀ * Real.exp (-4 * π ^ 2 * q * z₀ ^ 2)) ^ 2 := by
    rw [hlhs_sq, hrhs_sq]
    exact mul_lt_mul_of_pos_left hu_bound (sq_pos_of_pos hz₀)
  simpa only [phaseContrastGain, mul_assoc] using
    mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt) hc

/-- Global upper bound `phaseContrastGain c q z ≤ phaseContrastGain c q (optPropDist q)`. -/
theorem phaseContrastGain_le_opt {c q z : ℝ} (hc : 0 < c) (hq : 0 < q) (hz : 0 < z) :
    phaseContrastGain c q z ≤ phaseContrastGain c q (optPropDist q) := by
  by_cases h : z = optPropDist q
  · rw [h]
  · exact (phaseContrastGain_lt_opt hc hq hz h).le

/-- Exact derivative of the phase-contrast-under-haze gain function `phaseContrastGain c q`. -/
theorem hasDerivAt_phaseContrastGain (c q z : ℝ) :
    HasDerivAt (phaseContrastGain c q)
      (c * (1 - 8 * π ^ 2 * q * z ^ 2) * Real.exp (-4 * π ^ 2 * q * z ^ 2)) z := by
  have h1 : HasDerivAt (fun t : ℝ => c * t) c z := by
    simpa using (hasDerivAt_id z).const_mul c
  have h2 : HasDerivAt (fun t : ℝ => -4 * π ^ 2 * q * t ^ 2) (-8 * π ^ 2 * q * z) z := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z)
    convert hp.const_mul (-4 * π ^ 2 * q) using 1
    ring
  unfold phaseContrastGain
  convert h1.fun_mul h2.exp using 1
  ring

/-- First-order stationarity at the optimal propagation distance: `g'(z*) = 0`. -/
theorem deriv_phaseContrastGain_opt_eq_zero (c : ℝ) {q : ℝ} (hq : 0 < q) :
    deriv (phaseContrastGain c q) (optPropDist q) = 0 := by
  rw [(hasDerivAt_phaseContrastGain c q (optPropDist q)).deriv, sq_optPropDist hq]
  have hpi : 0 < π := Real.pi_pos
  rw [mul_inv_cancel₀ (by positivity)]
  ring

end FokkerPlanck

/-! ## Section 2: Two-distance separation & projected diffusion-tensor stability -/

section TwoDistance

/-- Two-distance Fokker–Planck estimator for the projected diffusion quadratic form `⟨D ξ, ξ⟩`. -/
noncomputable def twoDistQuadEst (z₁ z₂ δ μ : ℝ) (I₁ I₂ : R2 → ℂ) (ξ : R2) : ℝ :=
  (Real.log ‖paganinFilter z₁ δ μ I₁ ξ‖ - Real.log ‖paganinFilter z₂ δ μ I₂ ξ‖) /
    (4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2))

/-- Two-distance de-hazed estimator for the contact attenuation spectrum `Ahat ξ`. -/
noncomputable def twoDistContactEst (z₁ z₂ δ μ : ℝ) (I₁ I₂ : R2 → ℂ) (ξ : R2) : ℂ :=
  (Real.exp (4 * π ^ 2 * z₁ ^ 2 * twoDistQuadEst z₁ z₂ δ μ I₁ I₂ ξ) : ℂ) *
    paganinFilter z₁ δ μ I₁ ξ

private theorem log_norm_paganinFilter_anisoFP {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) {Ahat : R2 → ℂ} {ξ : R2} (hA : Ahat ξ ≠ 0) :
    Real.log ‖paganinFilter z δ μ (fun η => (anisoFPMult z δ μ D η : ℂ) * Ahat η) ξ‖ =
      -4 * π ^ 2 * z ^ 2 * quadForm2 D ξ + Real.log ‖Ahat ξ‖ := by
  rw [paganinFilter_anisoFP_apply hz hδ hμ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (darkFieldDamp_pos z D ξ).le,
    Real.log_mul (darkFieldDamp_pos z D ξ).ne' (norm_ne_zero_iff.2 hA),
    darkFieldDamp, Real.log_exp]

private theorem log_norm_paganinFilter_sub {z δ μ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (ξ : R2) :
    Real.log ‖w₁ / (paganinMult z δ μ ξ : ℂ)‖ - Real.log ‖w₂ / (paganinMult z δ μ ξ : ℂ)‖ =
      Real.log ‖w₁‖ - Real.log ‖w₂‖ := by
  have hp : 0 < paganinMult z δ μ ξ := paganinMult_pos hz hδ hμ ξ
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.log_div (norm_ne_zero_iff.2 hw₁) hp.ne',
    Real.log_div (norm_ne_zero_iff.2 hw₂) hp.ne']
  ring

/-- Exact two-distance recovery of `⟨D ξ, ξ⟩` from noiseless Fokker–Planck spectra. -/
theorem twoDistQuadEst_exact {z₁ z₂ δ μ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (D : Matrix (Fin 2) (Fin 2) ℝ) {Ahat : R2 → ℂ} {ξ : R2}
    (hA : Ahat ξ ≠ 0) :
    twoDistQuadEst z₁ z₂ δ μ
      (fun η => (anisoFPMult z₁ δ μ D η : ℂ) * Ahat η)
      (fun η => (anisoFPMult z₂ δ μ D η : ℂ) * Ahat η) ξ = quadForm2 D ξ := by
  have hz₂ : 0 ≤ z₂ := hz₁.trans hz₁₂.le
  have hdiff : 0 < z₂ ^ 2 - z₁ ^ 2 := by nlinarith
  have hpi : 0 < π := Real.pi_pos
  have hden : 4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2) ≠ 0 := by positivity
  rw [twoDistQuadEst, log_norm_paganinFilter_anisoFP hz₁ hδ hμ D hA,
    log_norm_paganinFilter_anisoFP hz₂ hδ hμ D hA,
    show (-4 * π ^ 2 * z₁ ^ 2 * quadForm2 D ξ + Real.log ‖Ahat ξ‖) -
        (-4 * π ^ 2 * z₂ ^ 2 * quadForm2 D ξ + Real.log ‖Ahat ξ‖) =
        4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2) * quadForm2 D ξ by ring,
    mul_div_cancel_left₀ _ hden]

/-- Exact two-distance recovery of the de-hazed contact spectrum `Ahat ξ`. -/
theorem twoDistContactEst_exact {z₁ z₂ δ μ : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (D : Matrix (Fin 2) (Fin 2) ℝ) {Ahat : R2 → ℂ} {ξ : R2}
    (hA : Ahat ξ ≠ 0) :
    twoDistContactEst z₁ z₂ δ μ
      (fun η => (anisoFPMult z₁ δ μ D η : ℂ) * Ahat η)
      (fun η => (anisoFPMult z₂ δ μ D η : ℂ) * Ahat η) ξ = Ahat ξ := by
  rw [twoDistContactEst, twoDistQuadEst_exact hz₁ hz₁₂ hδ hμ D hA,
    paganinFilter_anisoFP_apply hz₁ hδ hμ, darkFieldDamp, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add,
    show 4 * π ^ 2 * z₁ ^ 2 * quadForm2 D ξ + -4 * π ^ 2 * z₁ ^ 2 * quadForm2 D ξ = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **Quantitative two-distance quadratic-form stability**: relative log-amplitude noise `≤ η` at
two distances `0 ≤ z₁ < z₂` perturbs the estimated dark-field form by at most
`2 η / (4 π² (z₂² - z₁²))`. -/
theorem twoDistQuadEst_stability {z₁ z₂ δ μ η : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) {D : Matrix (Fin 2) (Fin 2) ℝ} {Ahat I₁ I₂ : R2 → ℂ} {ξ : R2}
    (hA : Ahat ξ ≠ 0) (hI₁ : I₁ ξ ≠ 0) (hI₂ : I₂ ξ ≠ 0)
    (he₁ : |Real.log ‖I₁ ξ‖ - Real.log ‖(anisoFPMult z₁ δ μ D ξ : ℂ) * Ahat ξ‖| ≤ η)
    (he₂ : |Real.log ‖I₂ ξ‖ - Real.log ‖(anisoFPMult z₂ δ μ D ξ : ℂ) * Ahat ξ‖| ≤ η) :
    |twoDistQuadEst z₁ z₂ δ μ I₁ I₂ ξ - quadForm2 D ξ| ≤
      2 * η / (4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2)) := by
  have hz₂ : 0 ≤ z₂ := hz₁.trans hz₁₂.le
  have hdiff : 0 < z₂ ^ 2 - z₁ ^ 2 := by nlinarith
  have hpi : 0 < π := Real.pi_pos
  have hden : 0 < 4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2) := by positivity
  let I₁z : R2 → ℂ := fun ζ => (anisoFPMult z₁ δ μ D ζ : ℂ) * Ahat ζ
  let I₂z : R2 → ℂ := fun ζ => (anisoFPMult z₂ δ μ D ζ : ℂ) * Ahat ζ
  have hI₁z : I₁z ξ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (anisoFPMult_pos hz₁ hδ hμ D ξ).ne') hA
  have hI₂z : I₂z ξ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (anisoFPMult_pos hz₂ hδ hμ D ξ).ne') hA
  rw [← twoDistQuadEst_exact hz₁ hz₁₂ hδ hμ D hA]
  have hsub : twoDistQuadEst z₁ z₂ δ μ I₁ I₂ ξ - twoDistQuadEst z₁ z₂ δ μ I₁z I₂z ξ =
      ((Real.log ‖paganinFilter z₁ δ μ I₁ ξ‖ - Real.log ‖paganinFilter z₁ δ μ I₁z ξ‖) -
        (Real.log ‖paganinFilter z₂ δ μ I₂ ξ‖ - Real.log ‖paganinFilter z₂ δ μ I₂z ξ‖)) /
        (4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2)) := by
    simp only [twoDistQuadEst]
    ring
  rw [hsub]
  simp only [paganinFilter]
  rw [log_norm_paganinFilter_sub hz₁ hδ hμ hI₁ hI₁z ξ,
    log_norm_paganinFilter_sub hz₂ hδ hμ hI₂ hI₂z ξ, abs_div, abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  linarith [abs_sub_le_abs_add (Real.log ‖I₁ ξ‖ - Real.log ‖I₁z ξ‖)
    (Real.log ‖I₂ ξ‖ - Real.log ‖I₂z ξ‖)]

/-- Reconstruct a symmetric `2 × 2` projected diffusion matrix from its quadratic form evaluated at
the 3 canonical probe directions `eb 0`, `eb 1`, `diagDir2`. -/
noncomputable def sym2FromQuad (q : R2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then q (eb i) else q diagDir2 - (q (eb 0) + q (eb 1)) / 2

theorem sym2FromQuad_isSymm (q : R2 → ℝ) : (sym2FromQuad q).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2FromQuad]

theorem sym2FromQuad_quadForm2 {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm) :
    sym2FromQuad (quadForm2 D) = D := by
  have h00 : sym2FromQuad (quadForm2 D) 0 0 = D 0 0 := by simp [sym2FromQuad, quadForm2_eb]
  have h11 : sym2FromQuad (quadForm2 D) 1 1 = D 1 1 := by simp [sym2FromQuad, quadForm2_eb]
  have h01 : sym2FromQuad (quadForm2 D) 0 1 = D 0 1 := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp only [sym2FromQuad, hne, ↓reduceIte, quadForm2_diagDir2 hD, quadForm2_eb]
    ring
  have h10 : sym2FromQuad (quadForm2 D) 1 0 = D 1 0 := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [sym2FromQuad, hne, ↓reduceIte, quadForm2_diagDir2 hD, quadForm2_eb]
    rw [hD.apply 0 1]
    ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- Squared Frobenius stability of 3-direction symmetric `2 × 2` polarization (constant `10`). -/
theorem sym2FromQuad_frobenius_sq_stability {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm)
    {q : R2 → ℝ} {ε : ℝ}
    (h0 : |q (eb 0) - quadForm2 D (eb 0)| ≤ ε)
    (h1 : |q (eb 1) - quadForm2 D (eb 1)| ≤ ε)
    (h01 : |q diagDir2 - quadForm2 D diagDir2| ≤ ε) :
    ∑ i : Fin 2, ∑ j : Fin 2, (sym2FromQuad q i j - D i j) ^ 2 ≤ 10 * ε ^ 2 := by
  have he0 : |sym2FromQuad q 0 0 - D 0 0| ≤ ε := by
    simpa only [sym2FromQuad, ↓reduceIte, quadForm2_eb] using h0
  have he1 : |sym2FromQuad q 1 1 - D 1 1| ≤ ε := by
    simpa only [sym2FromQuad, ↓reduceIte, quadForm2_eb] using h1
  have hoff_eq : (q diagDir2 - (q (eb 0) + q (eb 1)) / 2) - D 0 1 =
      (q diagDir2 - quadForm2 D diagDir2) -
        ((q (eb 0) - quadForm2 D (eb 0)) + (q (eb 1) - quadForm2 D (eb 1))) / 2 := by
    rw [quadForm2_diagDir2 hD, quadForm2_eb, quadForm2_eb]
    ring
  have hoff : |(q diagDir2 - (q (eb 0) + q (eb 1)) / 2) - D 0 1| ≤ 2 * ε := by
    rw [hoff_eq]
    have htri := abs_sub_le_abs_add (q diagDir2 - quadForm2 D diagDir2)
      (((q (eb 0) - quadForm2 D (eb 0)) + (q (eb 1) - quadForm2 D (eb 1))) / 2)
    have hdiv : |((q (eb 0) - quadForm2 D (eb 0)) + (q (eb 1) - quadForm2 D (eb 1))) / 2| ≤
        (|q (eb 0) - quadForm2 D (eb 0)| + |q (eb 1) - quadForm2 D (eb 1)|) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    linarith
  have he01 : |sym2FromQuad q 0 1 - D 0 1| ≤ 2 * ε := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa only [sym2FromQuad, hne, ↓reduceIte] using hoff
  have he10 : |sym2FromQuad q 1 0 - D 1 0| ≤ 2 * ε := by
    have hne : (1 : Fin 2) ≠ 0 := by decide
    rw [hD.apply 0 1]
    simpa only [sym2FromQuad, hne, ↓reduceIte] using hoff
  have hsq : ∀ {x b : ℝ}, |x| ≤ b → x ^ 2 ≤ b ^ 2 := fun h => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h4 : (2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
  simp only [Fin.sum_univ_two]
  linarith [hsq he0, hsq he1, hsq he01, hsq he10, h4]

/-- Full two-distance Frobenius stability for recovering the symmetric `2 × 2` projected diffusion
tensor `D` from noisy spectra at `0 ≤ z₁ < z₂`. -/
theorem twoDistTensorEst_frobenius_sq_stability {z₁ z₂ δ μ η : ℝ} (hz₁ : 0 ≤ z₁) (hz₁₂ : z₁ < z₂)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) {D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D.IsSymm)
    {Ahat I₁ I₂ : R2 → ℂ}
    (hA : ∀ ξ ∈ ({eb 0, eb 1, diagDir2} : Set R2), Ahat ξ ≠ 0)
    (hI₁ : ∀ ξ ∈ ({eb 0, eb 1, diagDir2} : Set R2), I₁ ξ ≠ 0)
    (hI₂ : ∀ ξ ∈ ({eb 0, eb 1, diagDir2} : Set R2), I₂ ξ ≠ 0)
    (he₁ : ∀ ξ ∈ ({eb 0, eb 1, diagDir2} : Set R2),
      |Real.log ‖I₁ ξ‖ - Real.log ‖(anisoFPMult z₁ δ μ D ξ : ℂ) * Ahat ξ‖| ≤ η)
    (he₂ : ∀ ξ ∈ ({eb 0, eb 1, diagDir2} : Set R2),
      |Real.log ‖I₂ ξ‖ - Real.log ‖(anisoFPMult z₂ δ μ D ξ : ℂ) * Ahat ξ‖| ≤ η) :
    ∑ i : Fin 2, ∑ j : Fin 2,
        (sym2FromQuad (twoDistQuadEst z₁ z₂ δ μ I₁ I₂) i j - D i j) ^ 2 ≤
      10 * (2 * η / (4 * π ^ 2 * (z₂ ^ 2 - z₁ ^ 2))) ^ 2 :=
  sym2FromQuad_frobenius_sq_stability hD
    (twoDistQuadEst_stability hz₁ hz₁₂ hδ hμ (hA _ (by simp)) (hI₁ _ (by simp)) (hI₂ _ (by simp))
      (he₁ _ (by simp)) (he₂ _ (by simp)))
    (twoDistQuadEst_stability hz₁ hz₁₂ hδ hμ (hA _ (by simp)) (hI₁ _ (by simp)) (hI₂ _ (by simp))
      (he₁ _ (by simp)) (he₂ _ (by simp)))
    (twoDistQuadEst_stability hz₁ hz₁₂ hδ hμ (hA _ (by simp)) (hI₁ _ (by simp)) (hI₂ _ (by simp))
      (he₁ _ (by simp)) (he₂ _ (by simp)))

end TwoDistance

/-! ## Section 3: 3D symmetric 2-tensor Transverse Ray Transform (TRT) & `L²` stability -/

section TRT3D

/-- Standard orthonormal basis vector `e_i` of `ℝ³ = E3`. -/
noncomputable abbrev e3 (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

theorem norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  fin_cases i <;> simp [e3]

/-- Six canonical unit sensitivity vectors polarizing symmetric `3 × 3` tensors in `ℝ³`. -/
noncomputable def trtProbeVec (m : Fin 6) : E3 :=
  match m.val with
  | 0 => e3 0
  | 1 => e3 1
  | 2 => e3 2
  | 3 => (Real.sqrt 2)⁻¹ • (e3 0 + e3 1)
  | 4 => (Real.sqrt 2)⁻¹ • (e3 0 + e3 2)
  | _ => (Real.sqrt 2)⁻¹ • (e3 1 + e3 2)

private theorem norm_diag_e3 {i j : Fin 3} (hij : i ≠ j) :
    ‖(Real.sqrt 2)⁻¹ • (e3 i + e3 j)‖ = 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hinner : ⟪e3 i, e3 j⟫ = 0 := by
    simp [e3, EuclideanSpace.inner_single_left, hij.symm]
  have hsum : ‖e3 i + e3 j‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_e3, norm_e3, hinner]
    norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul, mul_pow,
    Real.norm_of_nonneg (inv_nonneg.2 h2.le), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsum]
  norm_num

theorem norm_trtProbeVec (m : Fin 6) : ‖trtProbeVec m‖ = 1 := by
  fin_cases m
  · exact norm_e3 0
  · exact norm_e3 1
  · exact norm_e3 2
  · exact norm_diag_e3 (by decide)
  · exact norm_diag_e3 (by decide)
  · exact norm_diag_e3 (by decide)

/-- Complex quadratic contraction `∑ᵢⱼ Mᵢⱼ sᵢ sⱼ` of a `3 × 3` tensor against `s : E3`. -/
def quadForm3C (M : Fin 3 → Fin 3 → ℂ) (s : E3) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * (s i : ℂ) * (s j : ℂ)

private theorem sum_e3_e3 (M : Fin 3 → Fin 3 → ℂ) (a b : Fin 3) :
    ∑ p : Fin 3, ∑ q : Fin 3, M p q * (e3 a p : ℂ) * (e3 b q : ℂ) = M a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [e3]
    · intro q _ hqb; simp [e3, hqb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro p _ hpa
    exact Finset.sum_eq_zero fun q _ => by simp [e3, hpa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

theorem quadForm3C_e3 (M : Fin 3 → Fin 3 → ℂ) (i : Fin 3) : quadForm3C M (e3 i) = M i i :=
  sum_e3_e3 M i i

private theorem quadForm3C_diag_e3 {M : Fin 3 → Fin 3 → ℂ} (hM : ∀ i j, M i j = M j i)
    (i j : Fin 3) :
    quadForm3C M ((Real.sqrt 2)⁻¹ • (e3 i + e3 j)) = (M i i + 2 * M i j + M j j) / 2 := by
  have hsmul : quadForm3C M ((Real.sqrt 2)⁻¹ • (e3 i + e3 j)) =
      (((Real.sqrt 2)⁻¹ ^ 2 : ℝ) : ℂ) * quadForm3C M (e3 i + e3 j) := by
    simp only [quadForm3C, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hadd : quadForm3C M (e3 i + e3 j) = M i i + 2 * M i j + M j j := by
    have hexp : quadForm3C M (e3 i + e3 j) =
        (∑ p : Fin 3, ∑ q : Fin 3, M p q * (e3 i p : ℂ) * (e3 i q : ℂ)) +
        (∑ p : Fin 3, ∑ q : Fin 3, M p q * (e3 i p : ℂ) * (e3 j q : ℂ)) +
        (∑ p : Fin 3, ∑ q : Fin 3, M p q * (e3 j p : ℂ) * (e3 i q : ℂ)) +
        (∑ p : Fin 3, ∑ q : Fin 3, M p q * (e3 j p : ℂ) * (e3 j q : ℂ)) := by
      simp only [quadForm3C, PiLp.add_apply, Complex.ofReal_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp, sum_e3_e3, sum_e3_e3, sum_e3_e3, sum_e3_e3, hM j i]
    ring
  rw [hsmul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hadd]
  push_cast
  ring

/-- Sharp algebraic polarization bound: the squared Frobenius norm of any symmetric `3 × 3`
complex matrix is bounded by `5` times the sum of squared moduli over the 6 unit probes. -/
theorem sym3_frobenius_sq_le_five_mul_probes {M : Fin 3 → Fin 3 → ℂ}
    (hM : ∀ i j, M i j = M j i) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 ≤
      5 * ∑ m : Fin 6, ‖quadForm3C M (trtProbeVec m)‖ ^ 2 := by
  set r : Fin 6 → ℝ := fun m => ‖quadForm3C M (trtProbeVec m)‖
  have h0 : quadForm3C M (trtProbeVec 0) = M 0 0 := quadForm3C_e3 M 0
  have h1 : quadForm3C M (trtProbeVec 1) = M 1 1 := quadForm3C_e3 M 1
  have h2 : quadForm3C M (trtProbeVec 2) = M 2 2 := quadForm3C_e3 M 2
  have hoff : ∀ {a b c d : ℂ}, c = (a + 2 * d + b) / 2 →
      ‖d‖ ^ 2 ≤ (‖c‖ + (‖a‖ + ‖b‖) / 2) ^ 2 := fun {a b c d} hc => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [show d = c - (a + b) / 2 by rw [hc]; ring]
    calc ‖c - (a + b) / 2‖ ≤ ‖c‖ + ‖(a + b) / 2‖ := norm_sub_le _ _
      _ = ‖c‖ + ‖a + b‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ ‖c‖ + (‖a‖ + ‖b‖) / 2 := by gcongr; exact norm_add_le a b
  have h3 : quadForm3C M (trtProbeVec 3) = (M 0 0 + 2 * M 0 1 + M 1 1) / 2 :=
    quadForm3C_diag_e3 hM 0 1
  have h4 : quadForm3C M (trtProbeVec 4) = (M 0 0 + 2 * M 0 2 + M 2 2) / 2 :=
    quadForm3C_diag_e3 hM 0 2
  have h5 : quadForm3C M (trtProbeVec 5) = (M 1 1 + 2 * M 1 2 + M 2 2) / 2 :=
    quadForm3C_diag_e3 hM 1 2
  have hs01 : ‖M 0 1‖ ^ 2 ≤ (r 3 + (r 0 + r 1) / 2) ^ 2 := by
    simpa only [r, h0, h1] using hoff h3
  have hs02 : ‖M 0 2‖ ^ 2 ≤ (r 4 + (r 0 + r 2) / 2) ^ 2 := by
    simpa only [r, h0, h2] using hoff h4
  have hs12 : ‖M 1 2‖ ^ 2 ≤ (r 5 + (r 1 + r 2) / 2) ^ 2 := by
    simpa only [r, h1, h2] using hoff h5
  have hL : ∑ i : Fin 3, ∑ j : Fin 3, ‖M i j‖ ^ 2 =
      r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + 2 * ‖M 0 1‖ ^ 2 + 2 * ‖M 0 2‖ ^ 2 + 2 * ‖M 1 2‖ ^ 2 := by
    simp only [Fin.sum_univ_three, hM 1 0, hM 2 0, hM 2 1, r, h0, h1, h2]
    ring
  have hR : ∑ m : Fin 6, ‖quadForm3C M (trtProbeVec m)‖ ^ 2 =
      r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 + r 5 ^ 2 := by
    rw [Fin.sum_univ_six]
  rw [hL, hR]
  nlinarith [sq_nonneg (2 * r 3 - r 0 - r 1), sq_nonneg (r 0 - r 1),
    sq_nonneg (2 * r 4 - r 0 - r 2), sq_nonneg (r 0 - r 2),
    sq_nonneg (2 * r 5 - r 1 - r 2), sq_nonneg (r 1 - r 2),
    sq_nonneg (r 3), sq_nonneg (r 4), sq_nonneg (r 5)]

/-- Scalar contraction `x ↦ ∑ᵢⱼ Dᵢⱼ(x) sᵢ sⱼ` of a 3D tensor field along sensitivity `s`. -/
def tensorContract3D (D : Fin 3 → Fin 3 → E3 → ℂ) (s : E3) (x : E3) : ℂ :=
  quadForm3C (fun i j => D i j x) s

/-- **3D Transverse Ray Transform (TRT)** along ray direction `θ` and sensitivity `s ⊥ θ`:
`(𝓙 D)(θ, s, x) = ∫ t : ℝ, ∑ᵢⱼ Dᵢⱼ(x + t • θ) sᵢ sⱼ`. -/
noncomputable def trt3D (D : Fin 3 → Fin 3 → E3 → ℂ) (θ s x : E3) : ℂ :=
  xray (tensorContract3D D s) θ x

/-- Unit-slab Fourier slice of the 3D Transverse Ray Transform at frequency `ξ ⊥ θ`. -/
noncomputable def trt3DSlice (D : Fin 3 → Fin 3 → E3 → ℂ) (θ s ξ : E3) : ℂ :=
  ∫ x : E3, Set.indicator {x : E3 | ⟪x, θ⟫ ∈ Set.Icc (0 : ℝ) 1}
    (fun x => 𝐞 (-⟪x, ξ⟫) • trt3D D θ s x) x

private theorem hasCompactSupport_finsetSum {α ι β : Type*} [TopologicalSpace α] [R1Space α]
    [AddCommMonoid β] (t : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ t, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp)
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_tensorContract3D {D : Fin 3 → Fin 3 → E3 → ℂ}
    (hDc : ∀ i j, Continuous (D i j)) (s : E3) : Continuous (tensorContract3D D s) := by
  unfold tensorContract3D quadForm3C
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ =>
      ((hDc i j).mul continuous_const).mul continuous_const

private theorem hasCompactSupport_tensorContract3D {D : Fin 3 → Fin 3 → E3 → ℂ}
    (hDcs : ∀ i j, HasCompactSupport (D i j)) (s : E3) :
    HasCompactSupport (tensorContract3D D s) := by
  unfold tensorContract3D quadForm3C
  refine hasCompactSupport_finsetSum Finset.univ fun i _ =>
    hasCompactSupport_finsetSum Finset.univ fun j _ => ?_
  exact ((hDcs i j).mul_right (f' := fun _ : E3 => (s i : ℂ))).mul_right
    (f' := fun _ : E3 => (s j : ℂ))

/-- **3D TRT Fourier slice theorem**: for `ξ ⊥ θ` (`‖θ‖ = 1`), the slab Fourier slice of the
transverse ray transform equals `∑ᵢⱼ 𝓕 (Dᵢⱼ)(ξ) sᵢ sⱼ`. -/
theorem trt3D_fourier_slice {D : Fin 3 → Fin 3 → E3 → ℂ}
    (hDc : ∀ i j, Continuous (D i j)) (hDcs : ∀ i j, HasCompactSupport (D i j))
    {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪θ, ξ⟫ = 0) (s : E3) :
    trt3DSlice D θ s ξ = quadForm3C (fun i j => 𝓕 (D i j) ξ) s := by
  have htr_eq : trt3D D θ s = xray (tensorContract3D D s) θ := rfl
  rw [trt3DSlice, htr_eq,
    ← fourier_eq_slab_xray (continuous_tensorContract3D hDc s)
      (hasCompactSupport_tensorContract3D hDcs s) hθ hξ, Real.fourier_eq]
  have hsmul : ∀ x : E3, 𝐞 (-⟪x, ξ⟫) • tensorContract3D D s x =
      ∑ i : Fin 3, ∑ j : Fin 3, (𝐞 (-⟪x, ξ⟫) • D i j x) * (s i : ℂ) * (s j : ℂ) := by
    intro x
    simp only [tensorContract3D, quadForm3C, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  simp_rw [hsmul]
  have hint : ∀ i j : Fin 3,
      Integrable (fun x : E3 => (𝐞 (-⟪x, ξ⟫) • D i j x) * (s i : ℂ) * (s j : ℂ)) := fun i j =>
    (((Real.fourierIntegral_convergent_iff ξ).2
      ((hDc i j).integrable_of_hasCompactSupport (hDcs i j))).mul_const (s i : ℂ)).mul_const
      (s j : ℂ)
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [integral_mul_const, integral_mul_const, Real.fourier_eq]

/-- Dimension-3 orthogonality: every pair `(ξ, v)` admits a unit ray `θ` orthogonal to both. -/
theorem exists_perp_ray_3D (ξ v : E3) : ∃ θ : E3, ‖θ‖ = 1 ∧ ⟪θ, ξ⟫ = 0 ∧ ⟪θ, v⟫ = 0 :=
  exists_unit_perp ξ v

/-- Existence of a 6-direction family of transverse unit rays orthogonal to `ξ` and probes. -/
theorem exists_perp_ray_3D_family :
    ∃ θ : Fin 6 → E3 → E3, ∀ m ξ, ‖θ m ξ‖ = 1 ∧ ⟪θ m ξ, ξ⟫ = 0 ∧ ⟪θ m ξ, trtProbeVec m⟫ = 0 :=
  ⟨fun m ξ => Classical.choose (exists_perp_ray_3D ξ (trtProbeVec m)),
    fun m ξ => Classical.choose_spec (exists_perp_ray_3D ξ (trtProbeVec m))⟩

/-- **Pointwise Fourier-domain 3D TRT stability** (explicit constant `5`). -/
theorem trt3D_fourier_pointwise_stability {D : Fin 3 → Fin 3 → E3 → ℂ}
    (hDsym : ∀ i j, D i j = D j i)
    (hDc : ∀ i j, Continuous (D i j)) (hDcs : ∀ i j, HasCompactSupport (D i j))
    (ξ : E3) (θ : Fin 6 → E3) (hθ : ∀ m, ‖θ m‖ = 1 ∧ ⟪θ m, ξ⟫ = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, ‖𝓕 (D i j) ξ‖ ^ 2 ≤
      5 * ∑ m : Fin 6, ‖trt3DSlice D (θ m) (trtProbeVec m) ξ‖ ^ 2 := by
  have hFsym : ∀ i j, 𝓕 (D i j) ξ = 𝓕 (D j i) ξ := fun i j => by rw [hDsym i j]
  have hslice : ∀ m : Fin 6,
      trt3DSlice D (θ m) (trtProbeVec m) ξ = quadForm3C (fun i j => 𝓕 (D i j) ξ) (trtProbeVec m) :=
    fun m => trt3D_fourier_slice hDc hDcs (hθ m).1 (hθ m).2 (trtProbeVec m)
  simp_rw [hslice]
  exact sym3_frobenius_sq_le_five_mul_probes hFsym

/-- **Global `L²` stability of the 3D symmetric 2-tensor Transverse Ray Transform**:
Plancherel integrates the pointwise `≤ 5` polarization bound across all frequencies `ξ ∈ ℝ³`. -/
theorem trt3D_L2_stability {D : Fin 3 → Fin 3 → E3 → ℂ}
    (hDsym : ∀ i j, D i j = D j i)
    (hDc : ∀ i j, Continuous (D i j)) (hDcs : ∀ i j, HasCompactSupport (D i j))
    (θ : Fin 6 → E3 → E3)
    (hθ : ∀ m ξ, ‖θ m ξ‖ = 1 ∧ ⟪θ m ξ, ξ⟫ = 0 ∧ ⟪θ m ξ, trtProbeVec m⟫ = 0) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : E3, ‖D i j x‖ ^ 2 ≤
      5 * ∑ m : Fin 6, ∫ ξ : E3, ‖trt3DSlice D (θ m ξ) (trtProbeVec m) ξ‖ ^ 2 := by
  have hDi : ∀ i j, Integrable (D i j) := fun i j =>
    (hDc i j).integrable_of_hasCompactSupport (hDcs i j)
  have hD2 : ∀ i j, MemLp (D i j) 2 := fun i j =>
    (hDc i j).memLp_of_hasCompactSupport (hDcs i j)
  have hF2 : ∀ i j, MemLp (𝓕 (D i j)) 2 := fun i j =>
    memLp_two_fourier (hDi i j) (hD2 i j)
  have hFsq : ∀ i j, Integrable (fun ξ : E3 => ‖𝓕 (D i j) ξ‖ ^ 2) := fun i j =>
    (hF2 i j).norm.integrable_sq
  have hSsq : ∀ m : Fin 6,
      Integrable (fun ξ : E3 => ‖trt3DSlice D (θ m ξ) (trtProbeVec m) ξ‖ ^ 2) := fun m => by
    have hEq : (fun ξ : E3 => trt3DSlice D (θ m ξ) (trtProbeVec m) ξ) =
        fun ξ : E3 => quadForm3C (fun i j => 𝓕 (D i j) ξ) (trtProbeVec m) :=
      funext fun ξ => trt3D_fourier_slice hDc hDcs (hθ m ξ).1 (hθ m ξ).2.1 (trtProbeVec m)
    have hM2 : MemLp (fun ξ : E3 => quadForm3C (fun i j => 𝓕 (D i j) ξ) (trtProbeVec m)) 2 := by
      unfold quadForm3C
      exact memLp_finsetSum Finset.univ fun i _ =>
        memLp_finsetSum Finset.univ fun j _ =>
          ((hF2 i j).mul_const (trtProbeVec m i : ℂ)).mul_const (trtProbeVec m j : ℂ)
    have hEq_sq : (fun ξ : E3 => ‖trt3DSlice D (θ m ξ) (trtProbeVec m) ξ‖ ^ 2) =
        fun ξ : E3 => ‖quadForm3C (fun i j => 𝓕 (D i j) ξ) (trtProbeVec m)‖ ^ 2 :=
      congrArg (fun f : E3 → ℂ => fun ξ => ‖f ξ‖ ^ 2) hEq
    rw [hEq_sq]
    exact hM2.norm.integrable_sq
  have hLHS : ∑ i : Fin 3, ∑ j : Fin 3, ∫ x : E3, ‖D i j x‖ ^ 2 =
      ∫ ξ : E3, ∑ i : Fin 3, ∑ j : Fin 3, ‖𝓕 (D i j) ξ‖ ^ 2 := by
    have hP : ∀ i j, ∫ x : E3, ‖D i j x‖ ^ 2 = ∫ ξ : E3, ‖𝓕 (D i j) ξ‖ ^ 2 := fun i j =>
      (integral_norm_sq_fourier_eq (hDi i j) (hD2 i j)).symm
    simp_rw [hP]
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hFsq i j]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum Finset.univ fun j _ => hFsq i j).symm
  have hRHS : 5 * ∑ m : Fin 6, ∫ ξ : E3, ‖trt3DSlice D (θ m ξ) (trtProbeVec m) ξ‖ ^ 2 =
      ∫ ξ : E3, 5 * ∑ m : Fin 6, ‖trt3DSlice D (θ m ξ) (trtProbeVec m) ξ‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ => hSsq m]
  rw [hLHS, hRHS]
  exact integral_mono
    (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hFsq i j)
    ((integrable_finsetSum Finset.univ fun m _ => hSsq m).const_mul 5)
    fun ξ => trt3D_fourier_pointwise_stability hDsym hDc hDcs ξ (fun m => θ m ξ)
      fun m => ⟨(hθ m ξ).1, (hθ m ξ).2.1⟩

/-- **Complete 3D TRT injectivity (zero potential kernel)**: two continuous compactly supported
symmetric 2-tensor fields in `ℝ³` with identical transverse ray transforms coincide identically. -/
theorem trt3D_injective {D₁ D₂ : Fin 3 → Fin 3 → E3 → ℂ}
    (hSym₁ : ∀ i j, D₁ i j = D₁ j i) (hSym₂ : ∀ i j, D₂ i j = D₂ j i)
    (hDc₁ : ∀ i j, Continuous (D₁ i j)) (hDcs₁ : ∀ i j, HasCompactSupport (D₁ i j))
    (hDc₂ : ∀ i j, Continuous (D₂ i j)) (hDcs₂ : ∀ i j, HasCompactSupport (D₂ i j))
    (htrt : ∀ θ s : E3, ‖θ‖ = 1 → ‖s‖ = 1 → ⟪s, θ⟫ = 0 → ∀ x : E3,
      trt3D D₁ θ s x = trt3D D₂ θ s x) :
    D₁ = D₂ := by
  have hFeq : ∀ i j ξ, 𝓕 (D₁ i j) ξ = 𝓕 (D₂ i j) ξ := by
    intro i j ξ
    obtain ⟨θ, hθ⟩ := exists_perp_ray_3D_family
    let M : Fin 3 → Fin 3 → ℂ := fun a b => 𝓕 (D₁ a b) ξ - 𝓕 (D₂ a b) ξ
    have hMsym : ∀ a b, M a b = M b a := fun a b => by simp only [M, hSym₁ a b, hSym₂ a b]
    have hMprobe : ∀ m : Fin 6, quadForm3C M (trtProbeVec m) = 0 := fun m => by
      have hsθ : ⟪trtProbeVec m, θ m ξ⟫ = 0 := by rw [real_inner_comm]; exact (hθ m ξ).2.2
      have hxeq : ∀ x : E3, trt3D D₁ (θ m ξ) (trtProbeVec m) x =
          trt3D D₂ (θ m ξ) (trtProbeVec m) x :=
        htrt (θ m ξ) (trtProbeVec m) (hθ m ξ).1 (norm_trtProbeVec m) hsθ
      have hsl : trt3DSlice D₁ (θ m ξ) (trtProbeVec m) ξ =
          trt3DSlice D₂ (θ m ξ) (trtProbeVec m) ξ := by
        simp only [trt3DSlice, hxeq]
      rw [trt3D_fourier_slice hDc₁ hDcs₁ (hθ m ξ).1 (hθ m ξ).2.1,
        trt3D_fourier_slice hDc₂ hDcs₂ (hθ m ξ).1 (hθ m ξ).2.1] at hsl
      have hlin : quadForm3C M (trtProbeVec m) =
          quadForm3C (fun a b => 𝓕 (D₁ a b) ξ) (trtProbeVec m) -
            quadForm3C (fun a b => 𝓕 (D₂ a b) ξ) (trtProbeVec m) := by
        simp only [quadForm3C, M, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hlin, hsl, sub_self]
    have hbd := sym3_frobenius_sq_le_five_mul_probes hMsym
    simp_rw [hMprobe, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero] at hbd
    have hsum0 : ∑ a : Fin 3, ∑ b : Fin 3, ‖M a b‖ ^ 2 = 0 :=
      le_antisymm hbd (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hi0 : ∑ b : Fin 3, ‖M i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).1 hsum0 i (Finset.mem_univ i)
    have hij0 : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hi0 j (Finset.mem_univ j)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hij0))
  funext i j
  exact eq_of_fourier_eq (hDc₁ i j) (hDc₂ i j)
    ((hDc₁ i j).integrable_of_hasCompactSupport (hDcs₁ i j))
    ((hDc₂ i j).integrable_of_hasCompactSupport (hDcs₂ i j)) (hFeq i j)

end TRT3D

/-! ## Section 4: Single-axis scroll-CT non-uniqueness obstruction (Airy kernel) -/

section SingleAxisObstruction

/-- First derivative `-3 (max 0 (1 - ρ))²` of the compact radial `C²` bump `(max 0 (1 - ρ))³`. -/
def bump1 (ρ : ℝ) : ℝ := -3 * (max 0 (1 - ρ)) ^ 2

/-- Second derivative `6 max 0 (1 - ρ)` of the compact radial `C²` bump `(max 0 (1 - ρ))³`. -/
def bump2 (ρ : ℝ) : ℝ := 6 * max 0 (1 - ρ)

theorem bump1_eq_zero_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) : bump1 ρ = 0 := by
  simp [bump1, max_eq_left (by linarith : 1 - ρ ≤ 0)]

theorem bump2_eq_zero_of_one_le {ρ : ℝ} (hρ : 1 ≤ ρ) : bump2 ρ = 0 := by
  simp [bump2, max_eq_left (by linarith : 1 - ρ ≤ 0)]

theorem continuous_bump1 : Continuous bump1 :=
  continuous_const.mul ((continuous_const.max (continuous_const.sub continuous_id)).pow 2)

theorem continuous_bump2 : Continuous bump2 :=
  continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))

theorem hasDerivAt_bump1 (ρ : ℝ) : HasDerivAt bump1 (bump2 ρ) ρ := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · have hev : bump1 =ᶠ[𝓝 ρ] fun s : ℝ => -3 * (1 - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hs' : s < 1 := mem_Iio.1 hs
      simp [bump1, max_eq_right (by linarith : 0 ≤ 1 - s)]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) ρ := by
      simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_id' ρ)
    have hd : HasDerivAt (fun s : ℝ => -3 * (1 - s) ^ 2) (6 * (1 - ρ)) ρ := by
      convert (hsub.pow 2).const_mul (-3 : ℝ) using 1
      ring
    rw [bump2, max_eq_right (by linarith : 0 ≤ 1 - ρ)]
    exact hd.congr_of_eventuallyEq hev
  · have hb1 : bump1 1 = 0 := bump1_eq_zero_of_one_le le_rfl
    rw [bump2_eq_zero_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ => 3 * |t|) (fun t => ?_) ?_
    · rw [hb1, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : t = 0
      · simp [ht, bump1]
      · have hsq : (max (0 : ℝ) (-t)) ^ 2 ≤ |t| ^ 2 :=
          pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg t) (neg_le_abs t)) 2
        have hnn : 0 ≤ (max (0 : ℝ) (-t)) ^ 2 := sq_nonneg _
        rw [bump1, show 1 - (1 + t) = -t by ring, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hnn]
        have htpos : 0 < |t| := abs_pos.2 ht
        calc |t|⁻¹ * (3 * (max 0 (-t)) ^ 2) ≤ |t|⁻¹ * (3 * |t| ^ 2) := by gcongr
          _ = 3 * |t| := by field_simp [htpos.ne']
    · have h0 : Tendsto (fun t : ℝ => 3 * |t|) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ => (3 : ℝ) * |t|) := continuous_const.mul continuous_abs
        simpa using hc.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
  · have hev : bump1 =ᶠ[𝓝 ρ] fun _ : ℝ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact bump1_eq_zero_of_one_le hs.le
    rw [bump2_eq_zero_of_one_le hgt.le]
    exact (hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq hev

/-- Explicit compactly supported 3D Airy stress tensor in the kernel of single-axis scroll-CT TRT:
`D₀₀ = ∂₁² ψ`, `D₁₁ = ∂₀² ψ`, `D₀₁ = D₁₀ = -∂₀∂₁ ψ`, `Dᵢ₂ = D₂ᵢ = 0` for
`ψ(x) = (max 0 (1 - ‖x‖²))³`. -/
noncomputable def airyKernel3D (i j : Fin 3) : E3 → ℂ :=
  match i.val, j.val with
  | 0, 0 => fun x => ((2 * bump1 (‖x‖ ^ 2) + 4 * x 1 ^ 2 * bump2 (‖x‖ ^ 2) : ℝ) : ℂ)
  | 1, 1 => fun x => ((2 * bump1 (‖x‖ ^ 2) + 4 * x 0 ^ 2 * bump2 (‖x‖ ^ 2) : ℝ) : ℂ)
  | 0, 1 => fun x => ((-4 * x 0 * x 1 * bump2 (‖x‖ ^ 2) : ℝ) : ℂ)
  | 1, 0 => fun x => ((-4 * x 0 * x 1 * bump2 (‖x‖ ^ 2) : ℝ) : ℂ)
  | _, _ => fun _ => 0

theorem airyKernel3D_symm (i j : Fin 3) : airyKernel3D i j = airyKernel3D j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem airyKernel3D_zero_zero_at_zero : airyKernel3D 0 0 0 = ((-6 : ℝ) : ℂ) := by
  have hm : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have h00 : airyKernel3D 0 0 0 =
      ((2 * bump1 (‖(0 : E3)‖ ^ 2) + 4 * (0 : E3) 1 ^ 2 * bump2 (‖(0 : E3)‖ ^ 2) : ℝ) : ℂ) := rfl
  rw [h00]
  congr 1
  simp only [norm_zero, zero_pow two_ne_zero, PiLp.zero_apply, sub_zero, bump1, bump2, hm]
  norm_num

theorem airyKernel3D_ne_zero : airyKernel3D ≠ 0 := by
  intro h
  have h0 : airyKernel3D 0 0 0 = 0 := congrFun (congrFun (congrFun h 0) 0) 0
  rw [airyKernel3D_zero_zero_at_zero, Complex.ofReal_eq_zero] at h0
  norm_num at h0

theorem airyKernel3D_continuous (i j : Fin 3) : Continuous (airyKernel3D i j) := by
  have hb1 : Continuous (fun x : E3 => bump1 (‖x‖ ^ 2)) :=
    continuous_bump1.comp (continuous_norm.pow 2)
  have hb2 : Continuous (fun x : E3 => bump2 (‖x‖ ^ 2)) :=
    continuous_bump2.comp (continuous_norm.pow 2)
  have hx0 : Continuous (fun x : E3 => x 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have hx1 : Continuous (fun x : E3 => x 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
  fin_cases i <;> fin_cases j <;> dsimp only [airyKernel3D]
  · exact Complex.continuous_ofReal.comp
      ((continuous_const.mul hb1).add ((continuous_const.mul (hx1.pow 2)).mul hb2))
  · exact Complex.continuous_ofReal.comp (((continuous_const.mul hx0).mul hx1).mul hb2)
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp (((continuous_const.mul hx0).mul hx1).mul hb2)
  · exact Complex.continuous_ofReal.comp
      ((continuous_const.mul hb1).add ((continuous_const.mul (hx0.pow 2)).mul hb2))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

theorem airyKernel3D_hasCompactSupport (i j : Fin 3) : HasCompactSupport (airyKernel3D i j) := by
  refine HasCompactSupport.intro (K := Metric.closedBall (0 : E3) 1) (isCompact_closedBall 0 1)
    fun x hx => ?_
  have hgt : 1 < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have h1 : bump1 (‖x‖ ^ 2) = 0 := bump1_eq_zero_of_one_le (by nlinarith)
  have h2 : bump2 (‖x‖ ^ 2) = 0 := bump2_eq_zero_of_one_le (by nlinarith)
  fin_cases i <;> fin_cases j <;> dsimp only [airyKernel3D] <;> simp [h1, h2]

private theorem airyKernel3D_contract_eq {θ s : E3} (hθ : ‖θ‖ = 1) (hθ2 : θ 2 = 0)
    (hsθ : ⟪s, θ⟫ = 0) (x : E3) (t : ℝ) :
    tensorContract3D airyKernel3D s (x + t • θ) =
      (((s 1 * θ 0 - s 0 * θ 1) ^ 2 *
        (2 * bump1 (‖x‖ ^ 2 - ⟪x, θ⟫ ^ 2 + (⟪x, θ⟫ + t) ^ 2) +
          4 * (⟪x, θ⟫ + t) ^ 2 * bump2 (‖x‖ ^ 2 - ⟪x, θ⟫ ^ 2 + (⟪x, θ⟫ + t) ^ 2)) : ℝ) : ℂ) := by
  set c : ℝ := s 1 * θ 0 - s 0 * θ 1
  set a : ℝ := ⟪x, θ⟫
  set r2 : ℝ := ‖x‖ ^ 2 - a ^ 2
  have hθsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
    have hn := EuclideanSpace.real_norm_sq_eq θ
    rw [hθ, one_pow, Fin.sum_univ_three, hθ2] at hn
    linarith
  have hsθ2 : s 0 * θ 0 + s 1 * θ 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hsθ
    simp only [RCLike.inner_apply', RCLike.conj_to_real, hθ2, mul_zero, add_zero] at hsθ
    exact hsθ
  have hxa : x 0 * θ 0 + x 1 * θ 1 = a := by
    dsimp only [a]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply', RCLike.conj_to_real, hθ2, mul_zero, add_zero]
  have hs0 : s 0 = -c * θ 1 := by
    calc s 0 = s 0 * (θ 0 ^ 2 + θ 1 ^ 2) - θ 0 * (s 0 * θ 0 + s 1 * θ 1) := by
          rw [hθsq, hsθ2]; ring
      _ = -c * θ 1 := by dsimp only [c]; ring
  have hs1 : s 1 = c * θ 0 := by
    calc s 1 = s 1 * (θ 0 ^ 2 + θ 1 ^ 2) - θ 1 * (s 0 * θ 0 + s 1 * θ 1) := by
          rw [hθsq, hsθ2]; ring
      _ = c * θ 0 := by dsimp only [c]; ring
  have hnorm : ‖x + t • θ‖ ^ 2 = r2 + (a + t) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
    dsimp only [r2, a]
    ring
  have hdot : (x + t • θ) 0 * θ 0 + (x + t • θ) 1 * θ 1 = a + t := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (x 0 + t * θ 0) * θ 0 + (x 1 + t * θ 1) * θ 1
        = (x 0 * θ 0 + x 1 * θ 1) + t * (θ 0 ^ 2 + θ 1 ^ 2) := by ring
      _ = a + t := by rw [hxa, hθsq, mul_one]
  set u := x + t • θ
  have h00 : airyKernel3D 0 0 u = ((2 * bump1 (‖u‖ ^ 2) + 4 * u 1 ^ 2 * bump2 (‖u‖ ^ 2) : ℝ) : ℂ) :=
    rfl
  have h11 : airyKernel3D 1 1 u = ((2 * bump1 (‖u‖ ^ 2) + 4 * u 0 ^ 2 * bump2 (‖u‖ ^ 2) : ℝ) : ℂ) :=
    rfl
  have h01 : airyKernel3D 0 1 u = ((-4 * u 0 * u 1 * bump2 (‖u‖ ^ 2) : ℝ) : ℂ) := rfl
  have h10 : airyKernel3D 1 0 u = ((-4 * u 0 * u 1 * bump2 (‖u‖ ^ 2) : ℝ) : ℂ) := rfl
  have h02 : airyKernel3D 0 2 u = 0 := rfl
  have h12 : airyKernel3D 1 2 u = 0 := rfl
  have h20 : airyKernel3D 2 0 u = 0 := rfl
  have h21 : airyKernel3D 2 1 u = 0 := rfl
  have h22 : airyKernel3D 2 2 u = 0 := rfl
  simp only [tensorContract3D, quadForm3C, Fin.sum_univ_three,
    h00, h11, h01, h10, h02, h12, h20, h21, h22, zero_mul, add_zero]
  rw [hnorm]
  set b1 := bump1 (r2 + (a + t) ^ 2)
  set b2 := bump2 (r2 + (a + t) ^ 2)
  have hreal : (2 * b1 + 4 * u 1 ^ 2 * b2) * s 0 * s 0 +
      (-4 * u 0 * u 1 * b2) * s 0 * s 1 +
      ((-4 * u 0 * u 1 * b2) * s 1 * s 0 + (2 * b1 + 4 * u 0 ^ 2 * b2) * s 1 * s 1) =
      c ^ 2 * (2 * b1 + 4 * (a + t) ^ 2 * b2) := by
    rw [hs0, hs1]
    calc (2 * b1 + 4 * u 1 ^ 2 * b2) * (-c * θ 1) * (-c * θ 1) +
          (-4 * u 0 * u 1 * b2) * (-c * θ 1) * (c * θ 0) +
          ((-4 * u 0 * u 1 * b2) * (c * θ 0) * (-c * θ 1) +
            (2 * b1 + 4 * u 0 ^ 2 * b2) * (c * θ 0) * (c * θ 0))
        = c ^ 2 * (2 * b1 * (θ 0 ^ 2 + θ 1 ^ 2) + 4 * (u 0 * θ 0 + u 1 * θ 1) ^ 2 * b2) := by ring
      _ = c ^ 2 * (2 * b1 + 4 * (a + t) ^ 2 * b2) := by rw [hθsq, mul_one, hdot]
  rw [← hreal]
  push_cast
  ring

/-- Along every single-axis ray `θ ⊥ e₃` (`θ 2 = 0`, `‖θ‖ = 1`) and every transverse sensitivity
`s ⊥ θ`, the TRT of `airyKernel3D` vanishes identically at every basepoint `x`. -/
theorem airyKernel3D_single_axis_trt_eq_zero {θ s : E3} (hθ : ‖θ‖ = 1) (hθ2 : θ 2 = 0)
    (hsθ : ⟪s, θ⟫ = 0) (x : E3) : trt3D airyKernel3D θ s x = 0 := by
  set c : ℝ := s 1 * θ 0 - s 0 * θ 1
  set a : ℝ := ⟪x, θ⟫
  set r2 : ℝ := ‖x‖ ^ 2 - a ^ 2
  let F : ℝ → ℝ := fun t => c ^ 2 * (2 * (a + t) * bump1 (r2 + (a + t) ^ 2))
  let F' : ℝ → ℝ := fun t =>
    c ^ 2 * (2 * bump1 (r2 + (a + t) ^ 2) + 4 * (a + t) ^ 2 * bump2 (r2 + (a + t) ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have hat : HasDerivAt (fun τ : ℝ => a + τ) 1 t := by
      simpa using (hasDerivAt_const t a).fun_add (hasDerivAt_id' t)
    have hq : HasDerivAt (fun τ : ℝ => r2 + (a + τ) ^ 2) (2 * (a + t)) t := by
      convert (hasDerivAt_const t r2).add (hat.pow 2) using 1
      ring
    have hb : HasDerivAt (fun τ : ℝ => bump1 (r2 + (a + τ) ^ 2))
        (bump2 (r2 + (a + t) ^ 2) * (2 * (a + t))) t :=
      (hasDerivAt_bump1 _).comp t hq
    dsimp only [F, F']
    convert ((hat.const_mul (2 : ℝ)).mul hb).const_mul (c ^ 2) using 1
    ring
  have hr2_nn : 0 ≤ r2 := by
    have hcs : |a| ≤ ‖x‖ := by
      simpa only [a, hθ, mul_one] using abs_real_inner_le_norm x θ
    have hsq : a ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    dsimp only [r2]
    linarith
  have hvan : ∀ t : ℝ, t ∉ Set.Icc (-|a| - 1) (|a| + 1) → 1 ≤ r2 + (a + t) ^ 2 := fun t ht => by
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    have h1 : 1 ≤ (a + t) ^ 2 := by
      rcases ht with hlt | hgt
      · nlinarith [le_abs_self a]
      · nlinarith [neg_abs_le a]
    linarith
  have hF_cs : HasCompactSupport F :=
    HasCompactSupport.intro (K := Set.Icc (-|a| - 1) (|a| + 1))
      isCompact_Icc fun t ht => by
    simp [F, bump1_eq_zero_of_one_le (hvan t ht)]
  have hF'_cs : HasCompactSupport F' :=
    HasCompactSupport.intro (K := Set.Icc (-|a| - 1) (|a| + 1))
      isCompact_Icc fun t ht => by
    simp [F', bump1_eq_zero_of_one_le (hvan t ht), bump2_eq_zero_of_one_le (hvan t ht)]
  have hq_cont : Continuous (fun t : ℝ => r2 + (a + t) ^ 2) :=
    continuous_const.add ((continuous_const.add continuous_id).pow 2)
  have hF_cont : Continuous F :=
    continuous_const.mul
      ((continuous_const.mul (continuous_const.add continuous_id)).mul
        (continuous_bump1.comp hq_cont))
  have hF'_cont : Continuous F' :=
    continuous_const.mul
      ((continuous_const.mul (continuous_bump1.comp hq_cont)).add
        ((continuous_const.mul ((continuous_const.add continuous_id).pow 2)).mul
          (continuous_bump2.comp hq_cont)))
  rw [trt3D, xray]
  simp_rw [airyKernel3D_contract_eq hθ hθ2 hsθ x]
  change ∫ t : ℝ, (F' t : ℂ) = 0
  rw [integral_complex_ofReal,
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      (hF'_cont.integrable_of_hasCompactSupport hF'_cs)
      (hF_cont.integrable_of_hasCompactSupport hF_cs),
    Complex.ofReal_zero]

/-- **Single-axis scroll-CT non-uniqueness obstruction**: there exists an explicit nonzero,
continuous, compactly supported symmetric 3D 2-tensor field in the kernel of the single-axis
transverse ray transform (all rays orthogonal to the rotation axis `e₃`). -/
theorem single_axis_trt_nontrivial_kernel :
    ∃ D : Fin 3 → Fin 3 → E3 → ℂ,
      D ≠ 0 ∧ (∀ i j, D i j = D j i) ∧ (∀ i j, Continuous (D i j)) ∧
      (∀ i j, HasCompactSupport (D i j)) ∧
      ∀ θ s x : E3, ‖θ‖ = 1 → θ 2 = 0 → ⟪s, θ⟫ = 0 → trt3D D θ s x = 0 :=
  ⟨airyKernel3D, airyKernel3D_ne_zero, airyKernel3D_symm, airyKernel3D_continuous,
    airyKernel3D_hasCompactSupport, fun _ _ x hθ hθ2 hsθ =>
      airyKernel3D_single_axis_trt_eq_zero hθ hθ2 hsθ x⟩

end SingleAxisObstruction

/-! ## Section 5: Read-only bridge to curved outer-shell 2-tensor stability -/

section CurvedOuterShellBridge

/-- Euclidean trace `tr(D) = ∑ᵢ D(eᵢ, eᵢ)` of a continuous bilinear 2-tensor on `ℝ³ = E3`. -/
noncomputable def tensorTrace3D (D : E3 →L[ℝ] E3 →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin 3, D (e3 i) (e3 i)

/-- **Transverse trace identity**: for any orthonormal frame `(θ, u₁, u₂)` of `ℝ³`, the trace of
the projected transverse diffusion tensor `P_{θ⊥} D P_{θ⊥}` equals `tr(D) - D(θ, θ)`. -/
theorem transverse_trace_identity_3D (D : E3 →L[ℝ] E3 →L[ℝ] ℝ)
    {θ u₁ u₂ : E3} (hθ : ‖θ‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hθu₁ : ⟪θ, u₁⟫ = 0) (hθu₂ : ⟪θ, u₂⟫ = 0) (hu₁u₂ : ⟪u₁, u₂⟫ = 0) :
    D u₁ u₁ + D u₂ u₂ = tensorTrace3D D - D θ θ := by
  let v : Fin 3 → E3 := fun i =>
    match i.val with
    | 0 => θ
    | 1 => u₁
    | _ => u₂
  have hu₁θ : ⟪u₁, θ⟫ = 0 := by rw [real_inner_comm]; exact hθu₁
  have hu₂θ : ⟪u₂, θ⟫ = 0 := by rw [real_inner_comm]; exact hθu₂
  have hu₂u₁ : ⟪u₂, u₁⟫ = 0 := by rw [real_inner_comm]; exact hu₁u₂
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.2 fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp only [v] <;>
      simp [hθ, hu₁, hu₂, hθu₁, hθu₂, hu₁u₂, hu₁θ, hu₂θ, hu₂u₁]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let B := basisOfOrthonormalOfCardEqFinrank hv hcard
  have hBv : Orthonormal ℝ B := by
    simpa only [B, coe_basisOfOrthonormalOfCardEqFinrank] using hv
  let b : OrthonormalBasis (Fin 3) ℝ E3 := B.toOrthonormalBasis hBv
  have hb : ∀ k : Fin 3, b k = v k := fun k => by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, B, coe_basisOfOrthonormalOfCardEqFinrank]
  have htr : tensorTrace3D D = ∑ k : Fin 3, D (b k) (b k) := by
    calc tensorTrace3D D
        = ∑ i : Fin 3, D (∑ k : Fin 3, ⟪b k, e3 i⟫ • b k)
            (∑ l : Fin 3, ⟪b l, e3 i⟫ • b l) :=
          Finset.sum_congr rfl fun i _ => by rw [b.sum_repr' (e3 i)]
      _ = ∑ i : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            (⟪b k, e3 i⟫ * ⟪b l, e3 i⟫) * D (b l) (b k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : Fin 3, ∑ l : Fin 3,
            (∑ i : Fin 3, ⟪b k, e3 i⟫ * ⟪b l, e3 i⟫) * D (b l) (b k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
      _ = ∑ k : Fin 3, ∑ l : Fin 3, (if k = l then (1 : ℝ) else 0) * D (b l) (b k) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          have hkl : ∑ i : Fin 3, ⟪b k, e3 i⟫ * ⟪b l, e3 i⟫ = ⟪b k, b l⟫ := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [e3, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
              RCLike.inner_apply']
          rw [hkl, orthonormal_iff_ite.1 b.orthonormal k l]
      _ = ∑ k : Fin 3, D (b k) (b k) :=
          Finset.sum_congr rfl fun k _ => by simp
  have hv0 : v 0 = θ := rfl
  have hv1 : v 1 = u₁ := rfl
  have hv2 : v 2 = u₂ := rfl
  rw [Fin.sum_univ_three, hb 0, hb 1, hb 2, hv0, hv1, hv2] at htr
  linarith

/-- Curved-medium unpolarized dark-field X-ray integral along `(γ, γ')` in `(B_R, n(‖z‖)² |dz|²)`,
integrating the transverse trace `tr(P_{θ⊥} D) = tr(D) - D(θ, θ)` with respect to metric speed. -/
noncomputable def unpolarizedDarkFieldIntegral (n : ℝ → ℝ)
    (D : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (γ γ' : ℝ → E3) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (tensorTrace3D (D (γ t)) * ‖γ' t‖ ^ 2 - D (γ t) (γ' t) (γ' t)) / (n ‖γ t‖ * ‖γ' t‖)

/-- For trace-free anisotropic diffusion perturbations (`tr(D) = 0`), the unpolarized dark-field
integral equals minus the longitudinal symmetric 2-tensor geodesic X-ray integral `-I₂(D)`. -/
theorem unpolarizedDarkFieldIntegral_eq_neg_sym2TensorXRayIntegral (n : ℝ → ℝ)
    (D : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (γ γ' : ℝ → E3)
    (htr : ∀ t ∈ Set.Icc (0 : ℝ) 1, tensorTrace3D (D (γ t)) = 0) :
    unpolarizedDarkFieldIntegral n D γ γ' = -sym2TensorXRayIntegral n D γ γ' := by
  rw [unpolarizedDarkFieldIntegral, sym2TensorXRayIntegral, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
  rw [htr t ht']
  ring

/-- **Read-only curved outer-shell bridge**: for any `C²` simple Herglotz radial background `n`,
trace-free radial-gauged symmetric 2-tensor dark-field perturbations on `outerShell3D r₀ R`
inherit sharp `2/3`-Hölder stability directly from `CurvedHerglotzOuterShellTensorStability3D`. -/
theorem unpolarized_darkfield_outer_shell_holder_stability {n : ℝ → ℝ} {r₀ R : ℝ} (K : ℕ)
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hH : IsC2SimpleHerglotzRadial n R) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (D : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (M_h M_Dh B E_tail : ℝ),
        0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B → 0 ≤ E_tail →
        ContinuousOn D (outerShell3D r₀ R) →
        (∀ z ∈ outerShell3D r₀ R, ∀ u w : E3, D z u w = D z w u) →
        (∀ z ∈ outerShell3D r₀ R, ∀ w : E3, D z z w = 0) →
        (∀ z ∈ outerShell3D r₀ R, tensorTrace3D (D z) = 0) →
        (∀ z ∈ outerShell3D r₀ R, ‖D z‖ ≤ M_h) →
        (∀ z₁ ∈ outerShell3D r₀ R, ∀ z₂ ∈ outerShell3D r₀ R, ‖D z₁ - D z₂‖ ≤ M_Dh * ‖z₁ - z₂‖) →
        (∀ (e₁ e₂ : E3) (r : ℝ),
          ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫ = 0 → r ∈ Icc r₀ R →
          let u_e : ℝ → E3 := fun φ => Real.cos φ • e₁ + Real.sin φ • e₂
          let w_e : ℝ → E3 := fun φ => (-Real.sin φ) • e₁ + Real.cos φ • e₂
          |D (r • e₁) e₂ e₂ -
            ((1 / (2 * π)) * (∫ θ in (0 : ℝ)..2 * π, D (r • u_e θ) (w_e θ) (w_e θ)) +
             ∑ k ∈ Finset.Icc 1 K,
               (1 / π) * (∫ θ in (0 : ℝ)..2 * π,
                 D (r • u_e θ) (w_e θ) (w_e θ) * Real.cos ((k : ℝ) * θ)))| ≤ E_tail) →
        (∀ (x y : E3) (c : AdmissibleRadialCurve R x y),
          x ∈ Metric.sphere (0 : E3) R →
          y ∈ Metric.sphere (0 : E3) R →
          radialLen n c.γ c.γ' = radialBdryDist n R x y →
          (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
          |unpolarizedDarkFieldIntegral n D c.γ c.γ'| ≤ B) →
        ∀ z ∈ outerShell3D r₀ R,
          ‖D z‖ ≤ C_K * (B ^ (2 / 3 : ℝ) * (M_h + M_Dh) ^ (1 / 3 : ℝ) + B) + E_tail := by
  obtain ⟨C_K, hCK_pos, hstab⟩ :=
    outer_shell_sym2Tensor_bandlimited_stability_3D K hr₀ hr₀R hH
  refine ⟨C_K, hCK_pos, fun D M_h M_Dh B E_tail hMh hMDh hB hEt hDc hDsym hDrad hDtr hDbd hDlip
    hDtail hDF_bd z hz => ?_⟩
  have hX : ∀ (x y : E3) (c : AdmissibleRadialCurve R x y),
      x ∈ Metric.sphere (0 : E3) R →
      y ∈ Metric.sphere (0 : E3) R →
      radialLen n c.γ c.γ' = radialBdryDist n R x y →
      (∀ t ∈ Icc (0 : ℝ) 1, r₀ < ‖c.γ t‖) →
      |sym2TensorXRayIntegral n D c.γ c.γ'| ≤ B := by
    intro x y c hx hy hmin hgt
    have htr_c : ∀ t ∈ Icc (0 : ℝ) 1, tensorTrace3D (D (c.γ t)) = 0 := fun t ht =>
      hDtr (c.γ t) ⟨(hgt t ht).le, c.in_ball t ht⟩
    rw [← abs_neg,
      ← unpolarizedDarkFieldIntegral_eq_neg_sym2TensorXRayIntegral n D c.γ c.γ' htr_c]
    exact hDF_bd x y c hx hy hmin hgt
  exact hstab D M_h M_Dh B E_tail hMh hMDh hB hEt hDc hDsym hDrad hDbd hDlip hDtail hX z hz

end CurvedOuterShellBridge

end MathlibExt.Analysis.Scattering.AnisotropicDarkFieldXRay3D
