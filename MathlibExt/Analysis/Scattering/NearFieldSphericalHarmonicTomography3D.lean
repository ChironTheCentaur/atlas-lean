/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Near-Field Spherical Tomography on `∂B(0, R₀)` (3D Helmholtz)

Track F rung F1. Data are measured on the sphere `∂B(0, R₀)` of radius `R₀ > R` around a
scatterer `X ⊆ closedBall 0 R`, instead of at infinity.

## Main results

1. **Near-to-far-field error for every `R₀ > R` (`Section 1`).**
   `norm_helmholtzGreen3D_sub_asymptotic_le_of_lt` bounds the outgoing kernel against its far-field
   asymptote by `(R + |k| R² / 2) / (4π R₀ (R₀ - R))` for every `R₀ > R` (the existing
   `MultiAngleFarFieldTomography` bound needs `R₀ ≥ 2 R`). Consequently the normalized near-field
   datum `nearFieldNormalized k η u R₀ ω = R₀ e^{-ikR₀} uˢ(R₀ ω)` satisfies
   `‖nearFieldNormalized - A_∞(ω)‖ ≤ k² (R + |k| R²/2) √(vol X) / (4π (R₀ - R)) ‖η‖₂ ‖u‖_∞`
   (`norm_nearFieldNormalized_sub_farField_le`), an explicit `O(R₀⁻¹)` error.
2. **Spherical-Hankel transfer weights (`Section 2`).** Mathlib has neither spherical harmonics
   nor Hankel functions, so the outgoing spherical Hankel function is defined by its classical
   closed form `h_l(z) = (-i)^{l+1} (e^{iz} / z) w_l(z)`,
   `w_l(z) = ∑_{m ≤ l} (l+m)! / (m! (l-m)!) (i / (2z))^m` (`sphericalHankel1`, `transferWeight`).
   We prove `G_k(x) = (i k / 4π) h_0(k ‖x‖)` (`helmholtzGreen3D_eq_sphericalHankel1_zero`), the
   near-to-far transfer identity `z e^{-iz} i^{l+1} h_l(z) = w_l(z)`, and the explicit mode-wise
   bound `‖w_l(z) - 1‖ ≤ exp (l(l+1) / (2z)) - 1` (`norm_transferWeight_sub_one_le`), i.e. the
   `l`-th near-field transfer weight is `1 + O(l² / (k R₀))`.
   **Not proved:** the multipole (addition) theorem expanding `G_k` in `h_l Y_lm` for `l ≥ 1`.
3. **Near-field inverse Born–Neumann series (`Section 3`, `Section 4`).**
   `invBornSum_near_field_stability` (abstract): if near-field data `ψ` lie within `ε` of the exact
   far-field data `Φ(η)` and inside the inverse-Born data radius, the inverse Born series applied to
   `ψ` returns `η` up to `(1 - L)⁻¹ ‖K₁⁺‖ ε` with `L < 1`.
   `nearField_profile_inverseBorn_stability` (concrete, one known profile `η₀`, unknown strength
   `c`): the Lippmann–Schwinger system for the contrast `c η₀`, its exact far-field forward map, and
   the measured near-field datum on `∂B(0, R₀)`; the reconstruction error is at most
   `(1 - L)⁻¹ |a₀|⁻¹ k² (R + |k| R²/2) √(vol X) / (4π (R₀ - R)) |c| ‖η₀‖ ‖u_c‖`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-! ### Section 1: Near-to-far-field error on `∂B(0, R₀)` for every `R₀ > R` -/

section NearToFar

/-- Phase-error estimate `|‖R₀ ω - y‖ - (R₀ - ⟨y, ω⟩)| ≤ R² / (2 (R₀ - R))` for `R₀ > R`. -/
theorem abs_norm_smul_sub_sub_linear_le {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R)
    (hr : R < r) :
    |‖r • ω - y‖ - (r - ⟪y, ω⟫)| ≤ R ^ 2 / (2 * (r - R)) := by
  have hR0 : 0 ≤ R := (norm_nonneg y).trans hy
  have hrR : 0 < r - R := sub_pos.mpr hr
  have habs : |⟪y, ω⟫| ≤ R := inner_le_R_of_unit hω hy
  have hlin_ge : r - R ≤ r - ⟪y, ω⟫ := by linarith [(abs_le.mp habs).2]
  have hnorm_ge : r - R ≤ ‖r • ω - y‖ := norm_smul_sub_ge_sub hω hy (by linarith)
  have hsum_ge : 2 * (r - R) ≤ ‖r • ω - y‖ + (r - ⟪y, ω⟫) := by linarith
  have hsum_pos : 0 < ‖r • ω - y‖ + (r - ⟪y, ω⟫) := by linarith
  have hdiff_sq : (‖r • ω - y‖ - (r - ⟪y, ω⟫)) * (‖r • ω - y‖ + (r - ⟪y, ω⟫)) =
      ‖y‖ ^ 2 - ⟪y, ω⟫ ^ 2 := by
    have hsq := norm_smul_sub_sq (y := y) hω r
    nlinarith
  have hcs : ⟪y, ω⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 : |⟪y, ω⟫| ≤ ‖y‖ := by simpa [hω] using abs_real_inner_le_norm y ω
    nlinarith [sq_abs (⟪y, ω⟫), norm_nonneg y, abs_nonneg (⟪y, ω⟫)]
  have hle_num : ‖y‖ ^ 2 - ⟪y, ω⟫ ^ 2 ≤ R ^ 2 := by
    have h1 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    nlinarith [sq_nonneg (⟪y, ω⟫)]
  have hge0 : 0 ≤ ‖r • ω - y‖ - (r - ⟪y, ω⟫) := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  rw [abs_of_nonneg hge0, le_div_iff₀ (by positivity)]
  have h1 : (‖r • ω - y‖ - (r - ⟪y, ω⟫)) * (2 * (r - R)) ≤
      (‖r • ω - y‖ - (r - ⟪y, ω⟫)) * (‖r • ω - y‖ + (r - ⟪y, ω⟫)) :=
    mul_le_mul_of_nonneg_left hsum_ge hge0
  linarith

/-- Amplitude-error estimate `|‖R₀ ω - y‖⁻¹ - R₀⁻¹| ≤ R / (R₀ (R₀ - R))` for `R₀ > R`. -/
theorem abs_inv_norm_smul_sub_inv_le_of_lt {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R)
    (hr : R < r) :
    |‖r • ω - y‖⁻¹ - r⁻¹| ≤ R / (r * (r - R)) := by
  have hR0 : 0 ≤ R := (norm_nonneg y).trans hy
  have hr_pos : 0 < r := by linarith
  have hrR : 0 < r - R := sub_pos.mpr hr
  have hnorm_ge : r - R ≤ ‖r • ω - y‖ := norm_smul_sub_ge_sub hω hy hr_pos.le
  have hnorm_pos : 0 < ‖r • ω - y‖ := lt_of_lt_of_le hrR hnorm_ge
  have hdiff : |r - ‖r • ω - y‖| ≤ R := by
    have h1 : ‖r • ω‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_pos.le, hω, mul_one]
    have h2 : |‖r • ω‖ - ‖r • ω - y‖| ≤ ‖(r • ω) - (r • ω - y)‖ := abs_norm_sub_norm_le _ _
    have h3 : (r • ω) - (r • ω - y) = y := by abel
    rw [h1, h3] at h2
    exact h2.trans hy
  have heq : ‖r • ω - y‖⁻¹ - r⁻¹ = (r - ‖r • ω - y‖) / (‖r • ω - y‖ * r) := by
    field_simp [hnorm_pos.ne', hr_pos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hnorm_pos hr_pos)]
  have hden : r * (r - R) ≤ ‖r • ω - y‖ * r := by nlinarith
  calc |r - ‖r • ω - y‖| / (‖r • ω - y‖ * r)
      ≤ R / (r * (r - R)) := div_le_div₀ hR0 hdiff (by positivity) hden

/-- **Near-field kernel bound for every `R₀ > R`:**
`‖G_k(R₀ ω - y) - (e^{ikR₀} / (4π R₀)) e^{-ik⟨y, ω⟩}‖ ≤ (R + |k| R² / 2) / (4π R₀ (R₀ - R))`. -/
theorem norm_helmholtzGreen3D_sub_asymptotic_le_of_lt (k : ℝ) {ω y : R3} {R r : ℝ}
    (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) (hr : R < r) :
    ‖helmholtzGreen3D k (r • ω - y) -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ ≤
      (R + |k| * R ^ 2 / 2) / (4 * Real.pi * r * (r - R)) := by
  have hR0 : 0 ≤ R := (norm_nonneg y).trans hy
  have hr_pos : 0 < r := by linarith
  have hrR : 0 < r - R := sub_pos.mpr hr
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hnorm_pos : 0 < ‖r • ω - y‖ :=
    lt_of_lt_of_le hrR (norm_smul_sub_ge_sub hω hy hr_pos.le)
  set d := ‖r • ω - y‖
  set p := r - ⟪y, ω⟫
  have hexp_comb :
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) =
      Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    dsimp only [p]
    push_cast
    ring
  rw [hexp_comb, helmholtzGreen3D]
  have hG_arg : Complex.I * (k : ℂ) * (d : ℂ) = Complex.I * ((k * d : ℝ) : ℂ) := by
    push_cast; ring
  rw [hG_arg]
  have hsplit :
      Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) / ((4 * Real.pi * d : ℝ) : ℂ) -
        Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)) +
          ((r⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)))) := by
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast
    field_simp [h4pi, hd_ne, hr_ne]
    ring
  rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hterm1 :
      ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ))‖ ≤
        R / (r * (r - R)) := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_inv_norm_smul_sub_inv_le_of_lt hω hy hr
  have hterm2 :
      ‖((r⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)))‖ ≤
        |k| * R ^ 2 / (2 * r * (r - R)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hphase := norm_exp_I_mul_sub_le (k * d) (k * p)
    have hkp : |k * d - k * p| ≤ |k| * (R ^ 2 / (2 * (r - R))) := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_norm_smul_sub_sub_linear_le hω hy hr) (abs_nonneg k)
    calc r⁻¹ * ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k * p : ℝ) : ℂ))‖
        ≤ r⁻¹ * (|k| * (R ^ 2 / (2 * (r - R)))) :=
          mul_le_mul_of_nonneg_left (hphase.trans hkp) (inv_nonneg.mpr hr_pos.le)
      _ = |k| * R ^ 2 / (2 * r * (r - R)) := by
          field_simp
  have htri := norm_add_le
    (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)))
    (((r⁻¹ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((k * p : ℝ) : ℂ))))
  calc (4 * Real.pi)⁻¹ *
        ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)) +
          ((r⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)))‖
      ≤ (4 * Real.pi)⁻¹ * (R / (r * (r - R)) + |k| * R ^ 2 / (2 * r * (r - R))) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hterm1 hterm2)) (by positivity)
    _ = (R + |k| * R ^ 2 / 2) / (4 * Real.pi * r * (r - R)) := by
        field_simp

/-- Integrability of the Green's kernel integrand on the measurement sphere `‖x‖ = R₀ > R`. -/
theorem integrable_helmholtzGreen_mul_sphere (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : R < r) :
    Integrable (fun y : R3 => helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) := by
  have hrR : 0 < r - R := sub_pos.mpr hr
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, _⟩ := integrable_eta_mul_u_X hXfin η u
  refine (hηu_int.norm.const_mul (4 * Real.pi * (r - R))⁻¹).mono'
    (((measurable_helmholtzGreen3D k).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu_int.1) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
  have hge : r - R ≤ ‖r • ω - y‖ := norm_smul_sub_ge_sub hω hyR (by linarith [norm_nonneg y])
  have hG_le : ‖helmholtzGreen3D k (r • ω - y)‖ ≤ (4 * Real.pi * (r - R))⁻¹ := by
    rw [norm_helmholtzGreen3D]
    exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)

/-- **Near-field datum on `∂B(0, R₀)`:** the scattered field `uˢ(R₀ ω)` at the sensor `R₀ ω`. -/
def nearFieldData (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (r : ℝ) (ω : R3) : ℂ :=
  helmholtzVolumeRaw k η u (r • ω)

/-- **Normalized near-field datum** `R₀ e^{-ikR₀} uˢ(R₀ ω)` (the spherical-wave factor removed). -/
def nearFieldNormalized (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (r : ℝ) (ω : R3) : ℂ :=
  (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * nearFieldData k η u r ω

/-- **Near-field expansion for every `R₀ > R`:**
`‖uˢ(R₀ ω) - (e^{ikR₀} / R₀) A_∞(ω)‖ ≤
  k² (R + |k| R²/2) √(vol X) / (4π R₀ (R₀ - R)) ‖η‖₂ ‖u‖_∞`. -/
theorem norm_nearFieldData_sub_farField_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hR : 0 ≤ R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : R < r) :
    ‖nearFieldData k η u r ω -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
          farFieldAmplitude3D k η u ω‖ ≤
      k ^ 2 * (R + |k| * R ^ 2 / 2) * Real.sqrt (volume X).toReal /
        (4 * Real.pi * r * (r - R)) * ‖η‖ * ‖u‖ := by
  have hr_pos : 0 < r := by linarith
  have hrR : 0 < r - R := sub_pos.mpr hr
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, hηu_bound⟩ := integrable_eta_mul_u_X hXfin η u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set c_r : ℂ := Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)
  have hfar_eq :
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω =
      ((k ^ 2 : ℝ) : ℂ) *
        ∫ y in X, (c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
          ((η : L2R 3) y * u y) := by
    have hcoeff : Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) = ((k ^ 2 : ℝ) : ℂ) * c_r := by
      dsimp only [c_r]
      have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [h4pi, hr_ne]
    rw [farFieldAmplitude3D, ← mul_assoc, hcoeff, mul_assoc, ← integral_const_mul]
    congr 2
    ext y
    ring
  have hG_int : Integrable (fun y : R3 =>
      helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y)) μX :=
    integrable_helmholtzGreen_mul_sphere k hXsub η u hω hr
  have hfar_mble : Continuous (fun y : R3 =>
      c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).neg))
  have hfar_int : Integrable (fun y : R3 =>
      (c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)) μX := by
    refine (hηu_int.norm.const_mul (4 * Real.pi * r)⁻¹).mono'
      (hfar_mble.aestronglyMeasurable.mul hηu_int.1) (Eventually.of_forall fun y => ?_)
    have hcr_norm : ‖c_r‖ = (4 * Real.pi * r)⁻¹ := by
      dsimp only [c_r]
      rw [norm_div, show Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 4 * Real.pi * r), one_div]
    have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hcr_norm, hexp_norm, mul_one]
  have hsub_eq :
      nearFieldData k η u r ω -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X,
        (helmholtzGreen3D k (r • ω - y) -
          c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
          ((η : L2R 3) y * u y) := by
    rw [nearFieldData, helmholtzVolumeRaw, hfar_eq, ← mul_sub, ← integral_sub hG_int hfar_int]
    congr 2
    ext y
    ring
  rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  set C_r : ℝ := (R + |k| * R ^ 2 / 2) / (4 * Real.pi * r * (r - R))
  have hC_nn : 0 ≤ C_r := by positivity
  have hdiff_int : Integrable (fun y : R3 =>
      (helmholtzGreen3D k (r • ω - y) -
        c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)) μX := by
    have heq : (fun y : R3 =>
        (helmholtzGreen3D k (r • ω - y) -
          c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
          ((η : L2R 3) y * u y)) =
        (fun y : R3 => helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y) -
          (c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
            ((η : L2R 3) y * u y)) := by
      ext y; ring
    rw [heq]
    exact hG_int.sub hfar_int
  have hpoint : (fun y : R3 => ‖(helmholtzGreen3D k (r • ω - y) -
        c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)‖) ≤ᵐ[μX]
      fun y : R3 => C_r * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_helmholtzGreen3D_sub_asymptotic_le_of_lt k hω hyR hr) (norm_nonneg _)
  have hint_le : ‖∫ y in X,
      (helmholtzGreen3D k (r • ω - y) -
        c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)‖ ≤ C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    calc ‖∫ y in X,
            (helmholtzGreen3D k (r • ω - y) -
              c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
              ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖(helmholtzGreen3D k (r • ω - y) -
            c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
            ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, C_r * ‖(η : L2R 3) y * u y‖ :=
            integral_mono_ae hdiff_int.norm (hηu_int.norm.const_mul C_r) hpoint
      _ = C_r * ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_const_mul C_r _
      _ ≤ C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hηu_bound hC_nn
  calc k ^ 2 * ‖∫ y in X,
          (helmholtzGreen3D k (r • ω - y) -
            c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
            ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 * (C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg k)
    _ = k ^ 2 * (R + |k| * R ^ 2 / 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * r * (r - R)) * ‖η‖ * ‖u‖ := by
        dsimp only [C_r]; ring

/-- **`O(R₀⁻¹)` near-to-far-field error of the normalized sphere data for every `R₀ > R`:**
`‖R₀ e^{-ikR₀} uˢ(R₀ ω) - A_∞(ω)‖ ≤ k² (R + |k| R²/2) √(vol X) / (4π (R₀ - R)) ‖η‖₂ ‖u‖_∞`. -/
theorem norm_nearFieldNormalized_sub_farField_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hR : 0 ≤ R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : R < r) :
    ‖nearFieldNormalized k η u r ω - farFieldAmplitude3D k η u ω‖ ≤
      k ^ 2 * (R + |k| * R ^ 2 / 2) * Real.sqrt (volume X).toReal /
        (4 * Real.pi * (r - R)) * ‖η‖ * ‖u‖ := by
  have hr_pos : 0 < r := by linarith
  have hbd := norm_nearFieldData_sub_farField_le k hR hXsub η u hω hr
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hfac : nearFieldNormalized k η u r ω - farFieldAmplitude3D k η u ω =
      ((r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))) *
        (nearFieldData k η u r ω -
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω) := by
    rw [nearFieldNormalized, mul_sub]
    congr 1
    rw [show (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω) =
        (Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) * farFieldAmplitude3D k η u ω by
      field_simp, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hnorm_fac : ‖(r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ)))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      show -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r)) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hfac, norm_mul, hnorm_fac]
  calc r * ‖nearFieldData k η u r ω -
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω‖
      ≤ r * (k ^ 2 * (R + |k| * R ^ 2 / 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * r * (r - R)) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd hr_pos.le
    _ = k ^ 2 * (R + |k| * R ^ 2 / 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * (r - R)) * ‖η‖ * ‖u‖ := by
        field_simp

end NearToFar

/-! ### Section 2: Spherical-Hankel near-to-far transfer weights -/

section TransferWeights

open Nat in
/-- Classical spherical-Hankel coefficient `(l + m)! / (m! (l - m)!)`. -/
def hankelCoeff (l m : ℕ) : ℝ :=
  ((l + m)! : ℝ) / ((m ! : ℝ) * ((l - m)! : ℝ))

/-- **Near-to-far transfer weight of the `l`-th spherical mode:**
`w_l(z) = ∑_{m=0}^{l} (l + m)! / (m! (l - m)!) (i / (2z))^m`. -/
def transferWeight (l : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (l + 1), (hankelCoeff l m : ℂ) * (Complex.I / (2 * z)) ^ m

/-- **Outgoing spherical Hankel function** in closed form,
`h_l⁽¹⁾(z) = (-i)^{l+1} (e^{iz} / z) w_l(z)`. -/
def sphericalHankel1 (l : ℕ) (z : ℂ) : ℂ :=
  (-Complex.I) ^ (l + 1) * (Complex.exp (Complex.I * z) / z) * transferWeight l z

theorem hankelCoeff_zero (l : ℕ) : hankelCoeff l 0 = 1 := by
  have h : ((l.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
  simp [hankelCoeff, h]

theorem hankelCoeff_nonneg (l m : ℕ) : 0 ≤ hankelCoeff l m := by
  unfold hankelCoeff
  positivity

open Nat in
theorem hankelCoeff_succ {l m : ℕ} (h : m < l) :
    hankelCoeff l (m + 1) =
      hankelCoeff l m * (((l + m + 1) * (l - m) : ℕ) : ℝ) / ((m : ℝ) + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, l = m + 1 + t := ⟨l - (m + 1), by omega⟩
  have h1 : m + 1 + t - m = t + 1 := by omega
  have h2 : m + 1 + t - (m + 1) = t := by omega
  have h3 : m + 1 + t + (m + 1) = (m + 1 + t + m) + 1 := by omega
  unfold hankelCoeff
  rw [h1, h2, h3, Nat.factorial_succ (m + 1 + t + m), Nat.factorial_succ m,
    Nat.factorial_succ t]
  have hm : ((m ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have ht : ((t ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem hankelCoeff_le {l m : ℕ} (h : m ≤ l) :
    hankelCoeff l m ≤ ((l : ℝ) * (l + 1)) ^ m / (m.factorial : ℝ) := by
  induction m with
  | zero => simp [hankelCoeff_zero]
  | succ m ih =>
    have hml : m < l := by omega
    have ih' := ih hml.le
    rw [hankelCoeff_succ hml]
    have hq : ((((l + m + 1) * (l - m) : ℕ) : ℝ)) ≤ (l : ℝ) * (l + 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, l = m + 1 + t := ⟨l - (m + 1), by omega⟩
      have h1 : m + 1 + t - m = t + 1 := by omega
      rw [h1]
      push_cast
      nlinarith [sq_nonneg (m : ℝ), (m.cast_nonneg : (0 : ℝ) ≤ m)]
    have hq0 : (0 : ℝ) ≤ ((((l + m + 1) * (l - m) : ℕ) : ℝ)) := by positivity
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [hfac]
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hA : (0 : ℝ) ≤ (l : ℝ) * (l + 1) := by positivity
    have key : hankelCoeff l m * ((((l + m + 1) * (l - m) : ℕ) : ℝ)) * (m.factorial : ℝ) ≤
        ((l : ℝ) * (l + 1)) ^ m * ((l : ℝ) * (l + 1)) := by
      have h1 : hankelCoeff l m * (m.factorial : ℝ) ≤ ((l : ℝ) * (l + 1)) ^ m := by
        rwa [le_div_iff₀ hmf] at ih'
      calc hankelCoeff l m * ((((l + m + 1) * (l - m) : ℕ) : ℝ)) * (m.factorial : ℝ)
          = (hankelCoeff l m * (m.factorial : ℝ)) * ((((l + m + 1) * (l - m) : ℕ) : ℝ)) := by
            ring
        _ ≤ ((l : ℝ) * (l + 1)) ^ m * ((l : ℝ) * (l + 1)) :=
            mul_le_mul h1 hq hq0 (by positivity)
    calc hankelCoeff l m * ((((l + m + 1) * (l - m) : ℕ) : ℝ)) * (((m : ℝ) + 1) *
          (m.factorial : ℝ))
        = (hankelCoeff l m * ((((l + m + 1) * (l - m) : ℕ) : ℝ)) * (m.factorial : ℝ)) *
            ((m : ℝ) + 1) := by ring
      _ ≤ (((l : ℝ) * (l + 1)) ^ m * ((l : ℝ) * (l + 1))) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right key (by positivity)
      _ = ((l : ℝ) * (l + 1)) ^ (m + 1) * ((m : ℝ) + 1) := by ring

theorem transferWeight_zero (z : ℂ) : transferWeight 0 z = 1 := by
  simp [transferWeight, hankelCoeff_zero]

/-- `h_0⁽¹⁾(z) = e^{iz} / (i z)`. -/
theorem sphericalHankel1_zero (z : ℂ) :
    sphericalHankel1 0 z = Complex.exp (Complex.I * z) / (Complex.I * z) := by
  rw [sphericalHankel1, transferWeight_zero, zero_add, pow_one, mul_one]
  by_cases hz : z = 0
  · simp [hz]
  · field_simp
    rw [neg_eq_iff_eq_neg, Complex.I_sq]

/-- **The monopole mode is the Green's function:** `G_k(x) = (i k / 4π) h_0⁽¹⁾(k ‖x‖)` for
`k ≠ 0`, `x ≠ 0`. -/
theorem helmholtzGreen3D_eq_sphericalHankel1_zero {k : ℝ} (hk : k ≠ 0) {x : R3} (hx : x ≠ 0) :
    helmholtzGreen3D k x =
      (Complex.I * (k : ℂ) / ((4 * Real.pi : ℝ) : ℂ)) *
        sphericalHankel1 0 ((k : ℂ) * (‖x‖ : ℂ)) := by
  rw [sphericalHankel1_zero, helmholtzGreen3D]
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hx' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  rw [show Complex.I * ((k : ℂ) * (‖x‖ : ℂ)) = Complex.I * (k : ℂ) * (‖x‖ : ℂ) by ring]
  field_simp

/-- **Exact near-to-far transfer identity:** `z e^{-iz} i^{l+1} h_l⁽¹⁾(z) = w_l(z)` for `z ≠ 0`.
On the sphere `‖x‖ = R₀` the `l`-th outgoing mode `h_l(k R₀)` equals its far-field asymptote
`(-i)^{l+1} e^{ikR₀} / (k R₀)` times the transfer weight `w_l(k R₀)`. -/
theorem transferWeight_eq_sphericalHankel1 (l : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z * Complex.exp (-(Complex.I * z)) * Complex.I ^ (l + 1) * sphericalHankel1 l z =
      transferWeight l z := by
  rw [sphericalHankel1]
  have hpow : Complex.I ^ (l + 1) * (-Complex.I) ^ (l + 1) = 1 := by
    rw [← mul_pow, show Complex.I * -Complex.I = 1 by
      rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow]
  have hexp : Complex.exp (-(Complex.I * z)) * Complex.exp (Complex.I * z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc z * Complex.exp (-(Complex.I * z)) * Complex.I ^ (l + 1) *
        ((-Complex.I) ^ (l + 1) * (Complex.exp (Complex.I * z) / z) * transferWeight l z)
      = (Complex.I ^ (l + 1) * (-Complex.I) ^ (l + 1)) *
          (Complex.exp (-(Complex.I * z)) * Complex.exp (Complex.I * z)) * (z / z) *
            transferWeight l z := by ring
    _ = transferWeight l z := by rw [hpow, hexp, div_self hz, one_mul, one_mul, one_mul]

/-- **Explicit mode-wise transfer-weight bound:** for real `z > 0`,
`‖w_l(z) - 1‖ ≤ exp (l (l + 1) / (2 z)) - 1`. -/
theorem norm_transferWeight_sub_one_le (l : ℕ) {z : ℝ} (hz : 0 < z) :
    ‖transferWeight l (z : ℂ) - 1‖ ≤ Real.exp ((l : ℝ) * (l + 1) / (2 * z)) - 1 := by
  set a : ℝ := (l : ℝ) * (l + 1) / (2 * z) with ha_def
  have ha : 0 ≤ a := by positivity
  have hnorm_q : ‖Complex.I / (2 * (z : ℂ))‖ = 1 / (2 * z) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hz, show ‖(2 : ℂ)‖ = 2 by simp]
  have hsplit : transferWeight l (z : ℂ) - 1 =
      ∑ m ∈ Finset.range l,
        (hankelCoeff l (m + 1) : ℂ) * (Complex.I / (2 * (z : ℂ))) ^ (m + 1) := by
    rw [transferWeight, Finset.sum_range_succ', hankelCoeff_zero]
    simp
  rw [hsplit]
  have hterm : ∀ m ∈ Finset.range l,
      ‖(hankelCoeff l (m + 1) : ℂ) * (Complex.I / (2 * (z : ℂ))) ^ (m + 1)‖ ≤
        a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro m hm
    have hml : m + 1 ≤ l := by simpa [Finset.mem_range] using hm
    rw [norm_mul, norm_pow, hnorm_q, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hankelCoeff_nonneg _ _)]
    have hc := hankelCoeff_le hml
    calc hankelCoeff l (m + 1) * (1 / (2 * z)) ^ (m + 1)
        ≤ ((l : ℝ) * (l + 1)) ^ (m + 1) / ((m + 1).factorial : ℝ) * (1 / (2 * z)) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = a ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          rw [ha_def, div_pow, div_pow, one_pow]
          field_simp
  calc ‖∑ m ∈ Finset.range l,
          (hankelCoeff l (m + 1) : ℂ) * (Complex.I / (2 * (z : ℂ))) ^ (m + 1)‖
      ≤ ∑ m ∈ Finset.range l,
          ‖(hankelCoeff l (m + 1) : ℂ) * (Complex.I / (2 * (z : ℂ))) ^ (m + 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range l, a ^ (m + 1) / ((m + 1).factorial : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (l + 1), a ^ i / (i.factorial : ℝ)) - 1 := by
        rw [Finset.sum_range_succ']
        simp
    _ ≤ Real.exp a - 1 := by
        have := Real.sum_le_exp_of_nonneg ha (l + 1)
        linarith

/-- **`O(R₀⁻¹)` transfer weight at the sensor radius:** for `k > 0`, `R₀ > 0`,
`‖w_l(k R₀) - 1‖ ≤ (l (l + 1) / (2 k R₀)) exp (l (l + 1) / (2 k R₀))`. -/
theorem norm_transferWeight_sub_one_le_inv (l : ℕ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ‖transferWeight l ((k * r : ℝ) : ℂ) - 1‖ ≤
      (l : ℝ) * (l + 1) / (2 * k * r) * Real.exp ((l : ℝ) * (l + 1) / (2 * k * r)) := by
  have hkr : 0 < k * r := mul_pos hk hr
  have h := norm_transferWeight_sub_one_le l hkr
  set a : ℝ := (l : ℝ) * (l + 1) / (2 * k * r)
  have ha_eq : (l : ℝ) * (l + 1) / (2 * (k * r)) = a := by
    simp only [a]; ring
  rw [ha_eq] at h
  have hexp : Real.exp a - 1 ≤ a * Real.exp a := by
    have h1 := Real.add_one_le_exp (-a)
    have h2 : Real.exp (-a) * Real.exp a = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos a]
  exact h.trans hexp

end TransferWeights

/-! ### Section 3: Near-field inverse Born–Neumann series (abstract perturbation form) -/

section AbstractNearField

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]

/-- **Near-field data drive the inverse Born series with explicit stability.**
Let `η` lie in the critical contrast ball, so the inverse Born series recovers it exactly from its
far-field data `Φ(η)`. If near-field data `ψ` satisfy `‖ψ - Φ(η)‖ ≤ ε` with
`‖G‖ (‖K₁⁺ Φ(η)‖ + ‖K₁⁺‖ ε) < sharpDataRadius r`, then the series on `ψ` converges and
`‖η_*(ψ) - η‖ ≤ (1 - L)⁻¹ ‖K₁⁺‖ ε` for some `L < 1`. -/
theorem invBornSum_near_field_stability (S : LippmannSchwingerSystem 𝕜 E U F)
    (K₁_inv : F →L[𝕜] E) (hleft : ∀ x : E, K₁_inv (S.firstBorn x) = x) {η : E}
    (hη_ball : ‖S.G‖ * ‖η‖ < sharpContrastRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖))
    {ψ : F} {ε : ℝ} (hclose : ‖ψ - S.forwardMap η‖ ≤ ε)
    (hrad : ‖S.G‖ * (‖K₁_inv (S.forwardMap η)‖ + ‖K₁_inv‖ * ε) <
      sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖)) :
    ‖S.G‖ * ‖K₁_inv ψ‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) ∧
    S.invBornSum K₁_inv (S.forwardMap η) = η ∧
    ∃ L : ℝ, L < 1 ∧ ‖S.invBornSum K₁_inv ψ - η‖ ≤ (1 - L)⁻¹ * (‖K₁_inv‖ * ε) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hclose
  have hKψ : ‖K₁_inv ψ‖ ≤ ‖K₁_inv (S.forwardMap η)‖ + ‖K₁_inv‖ * ε := by
    have h1 : K₁_inv ψ = K₁_inv (S.forwardMap η) + K₁_inv (ψ - S.forwardMap η) := by
      rw [map_sub]; abel
    rw [h1]
    have h2 : ‖K₁_inv (ψ - S.forwardMap η)‖ ≤ ‖K₁_inv‖ * ε :=
      (K₁_inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left hclose (norm_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)
  have hψ : ‖S.G‖ * ‖K₁_inv ψ‖ < sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hKψ (norm_nonneg S.G)) hrad
  have hΦ : ‖S.G‖ * ‖K₁_inv (S.forwardMap η)‖ <
      sharpDataRadius (‖K₁_inv‖ * ‖S.M‖ * ‖S.u₀‖) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg S.G)) hrad
    have : 0 ≤ ‖K₁_inv‖ * ε := mul_nonneg (norm_nonneg _) hε
    linarith
  have hexact : S.invBornSum K₁_inv (S.forwardMap η) = η :=
    (S.inverseBornSeries_recovers_of_data_bound K₁_inv hleft hη_ball hΦ).tsum_eq
  refine ⟨hψ, hexact, ?_⟩
  have hstab := S.norm_invBornSum_sub_le K₁_inv hψ hΦ
  obtain ⟨hL, hbd⟩ := hstab
  have h2 : ‖K₁_inv (ψ - S.forwardMap η)‖ ≤ ‖K₁_inv‖ * ε :=
    (K₁_inv.le_opNorm _).trans (mul_le_mul_of_nonneg_left hclose (norm_nonneg _))
  refine ⟨_, hL, ?_⟩
  calc ‖S.invBornSum K₁_inv ψ - η‖
      = ‖S.invBornSum K₁_inv ψ - S.invBornSum K₁_inv (S.forwardMap η)‖ := by rw [hexact]
    _ ≤ _ := hbd
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sub_pos.mpr hL).le)

end AbstractNearField

/-! ### Section 4: Concrete near-field inversion of a known profile with unknown strength -/

section ProfileNearField

/-- Scaling of the volume potential in the contrast: `uˢ[c η] = c uˢ[η]`. -/
theorem helmholtzVolumeRaw_smul (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (c : ℂ)
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) :
    helmholtzVolumeRaw k (c • η) u x = c * helmholtzVolumeRaw k η u x := by
  unfold helmholtzVolumeRaw
  have hcoe : ((c • η : SupportedL2 X hX) : L2R 3) = c • (η : L2R 3) := rfl
  have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) *
        (((c • η : SupportedL2 X hX) : L2R 3) y * u y))
      =ᵐ[(volume : Measure R3).restrict X]
      fun y : R3 => c * (helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
    rw [hcoe, hy, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hcongr, integral_const_mul]; ring

/-- Scaling of the far-field amplitude in the contrast: `A_∞[c η] = c A_∞[η]`. -/
theorem farFieldAmplitude3D_smul (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (c : ℂ)
    (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    farFieldAmplitude3D k (c • η) u ω = c * farFieldAmplitude3D k η u ω := by
  unfold farFieldAmplitude3D
  have hcoe : ((c • η : SupportedL2 X hX) : L2R 3) = c • (η : L2R 3) := rfl
  have hcongr : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        (((c • η : SupportedL2 X hX) : L2R 3) y * u y))
      =ᵐ[(volume : Measure R3).restrict X]
      fun y : R3 => c * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        ((η : L2R 3) y * u y)) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
    rw [hcoe, hy, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hcongr, integral_const_mul]; ring

/-- Integrability of the far-field integrand on a bounded scatterer. -/
theorem integrable_farField_integrand (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    Integrable (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((η : L2R 3) y * u y)) ((volume : Measure R3).restrict X) := by
  obtain ⟨hηu_int, _⟩ := integrable_eta_mul_u_X hXfin η u
  have hcont : Continuous (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).neg)
  refine hηu_int.norm.mono' (hcont.aestronglyMeasurable.mul hηu_int.1)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, show -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Far-field bound `|A_∞(ω)| ≤ (k² / 4π) √(vol X) ‖η‖₂ ‖u‖_∞`. -/
theorem norm_farFieldAmplitude3D_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    ‖farFieldAmplitude3D k η u ω‖ ≤
      k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ := by
  obtain ⟨_, hbound⟩ := integrable_eta_mul_u_X hXfin η u
  unfold farFieldAmplitude3D
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hint : ‖∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((η : L2R 3) y * u y)‖ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq_of_le ?_ hbound)
    congr 1
    ext y
    rw [norm_mul, show -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc k ^ 2 / (4 * Real.pi) * ‖∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 / (4 * Real.pi) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by ring

/-- The far-field sensor functional `u ↦ A_∞(ω; k, η₀, u)` as a bounded linear map on `L^∞(X)`. -/
def farFieldCLM (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    (η₀ : SupportedL2 X hX) (ω : R3) : LInfR3 X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => farFieldAmplitude3D k η₀ u ω
      map_add' := fun u v => by
        unfold farFieldAmplitude3D
        have hcongr : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
              ((η₀ : L2R 3) y * (u + v) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
                ((η₀ : L2R 3) y * u y) +
              Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η₀ : L2R 3) y * v y) := by
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_farField_integrand k hXfin η₀ u ω)
            (integrable_farField_integrand k hXfin η₀ v ω), mul_add]
      map_smul' := fun c u => by
        unfold farFieldAmplitude3D
        have hcongr : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
              ((η₀ : L2R 3) y * (c • u) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
                ((η₀ : L2R 3) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
    (k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η₀‖)
    fun u => norm_farFieldAmplitude3D_le k hXfin η₀ u ω

theorem farFieldCLM_apply (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    (η₀ : SupportedL2 X hX) (ω u : _) :
    farFieldCLM k hX hXfin η₀ ω u = farFieldAmplitude3D k η₀ u ω := rfl

/-- **One-profile near-field Lippmann–Schwinger system.** Contrast `c η₀` with known profile
`η₀ ∈ L²(X)` and unknown complex strength `c`; incident plane wave `e^{ik⟨x, θ⟩}`;
`G(c) = c V_{k, η₀}`; the measured quantity is the far-field amplitude in direction `ω`,
`M(c) u = c A_∞(ω; k, η₀, u)`. -/
def profileSystem (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX) :
    LippmannSchwingerSystem ℂ ℂ (LInfR3 X) ℂ where
  G := (ContinuousLinearMap.id ℂ ℂ).smulRight (helmholtzVolumeOp k hX hR hXsub η₀)
  M := (ContinuousLinearMap.id ℂ ℂ).smulRight
    (farFieldCLM k hX (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne η₀ ω)
  u₀ := incidentPlaneWave k θ X

/-- The first-Born far-field datum of the profile, `a₀ = A_∞(ω; k, η₀, e^{ik⟨·, θ⟩})`. -/
def profileBornAmplitude (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X)
    (η₀ : SupportedL2 X hX) : ℂ :=
  farFieldAmplitude3D k η₀ (incidentPlaneWave k θ X) ω

/-- The explicit left inverse `K₁⁺ z = z / a₀` of the first-Born map `c ↦ c a₀`. -/
def profileLeftInverse (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X)
    (η₀ : SupportedL2 X hX) : ℂ →L[ℂ] ℂ :=
  (profileBornAmplitude k θ ω hX η₀)⁻¹ • ContinuousLinearMap.id ℂ ℂ

/-- Scaling of the volume operator in the contrast: `V_{k, c η} = c V_{k, η}`. -/
theorem helmholtzVolumeOp_smul (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (c : ℂ) (η : SupportedL2 X hX) :
    helmholtzVolumeOp k hX hR hXsub (c • η) = c • helmholtzVolumeOp k hX hR hXsub η := by
  ext1 u
  apply Lp.ext
  rw [FunLike.coe_smul, Pi.smul_apply]
  filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub (c • η) u,
    Lp.coeFn_smul c (helmholtzVolumeOp k hX hR hXsub η u),
    helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, helmholtzVolumeRaw_smul]

theorem profileSystem_G_apply (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX) (c : ℂ) :
    (profileSystem k θ ω hX hR hXsub η₀).G c = helmholtzVolumeOp k hX hR hXsub (c • η₀) := by
  rw [helmholtzVolumeOp_smul]
  simp [profileSystem]

theorem profileSystem_M_apply (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX) (c : ℂ)
    (u : LInfR3 X) :
    (profileSystem k θ ω hX hR hXsub η₀).M c u = farFieldAmplitude3D k (c • η₀) u ω := by
  rw [farFieldAmplitude3D_smul]
  simp [profileSystem, farFieldCLM_apply]

theorem profileLeftInverse_leftInverse (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX)
    (ha₀ : profileBornAmplitude k θ ω hX η₀ ≠ 0) (x : ℂ) :
    profileLeftInverse k θ ω hX η₀ ((profileSystem k θ ω hX hR hXsub η₀).firstBorn x) = x := by
  rw [firstBorn_apply, profileSystem_M_apply, farFieldAmplitude3D_smul]
  change (profileBornAmplitude k θ ω hX η₀)⁻¹ • (x * profileBornAmplitude k θ ω hX η₀) = x
  rw [smul_eq_mul]
  field_simp

theorem norm_profileLeftInverse_le (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X)
    (η₀ : SupportedL2 X hX) :
    ‖profileLeftInverse k θ ω hX η₀‖ ≤ ‖profileBornAmplitude k θ ω hX η₀‖⁻¹ := by
  unfold profileLeftInverse
  refine (norm_smul_le (profileBornAmplitude k θ ω hX η₀)⁻¹ (ContinuousLinearMap.id ℂ ℂ)).trans ?_
  rw [norm_inv]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
    (ContinuousLinearMap.norm_id_le)

/-- **Explicit near-field error budget** on `∂B(0, R₀)`:
`ε(R₀) = k² (R + |k| R²/2) √(vol X) / (4π (R₀ - R)) ‖c η₀‖ ‖u_c‖`. -/
def profileNearFieldBudget (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX) (c : ℂ)
    (r : ℝ) : ℝ :=
  k ^ 2 * (R + |k| * R ^ 2 / 2) * Real.sqrt (volume X).toReal / (4 * Real.pi * (r - R)) *
    ‖c • η₀‖ * ‖(profileSystem k θ ω hX hR hXsub η₀).totalField c‖

/-- **Concrete near-field inverse Born–Neumann theorem with explicit `(R₀, R, k)` stability.**
For a contrast `c η₀` in the critical ball:
1. `u_c = totalField c` solves the Lippmann–Schwinger equation `u_c = u₀ + V_{k, c η₀} u_c`;
2. the exact data are the physical far-field amplitude `Φ(c) = A_∞(ω; k, c η₀, u_c)`;
3. the measured near-field datum `ψ(R₀) = R₀ e^{-ikR₀} uˢ[c η₀, u_c](R₀ ω)` on `∂B(0, R₀)` lies
   within `ε(R₀) = profileNearFieldBudget … R₀` of `Φ(c)`;
4. whenever `‖G‖ (‖K₁⁺ Φ(c)‖ + |a₀|⁻¹ ε(R₀)) < sharpDataRadius r`, the inverse Born series on the
   near-field datum converges and `|c_*(ψ(R₀)) - c| ≤ (1 - L)⁻¹ |a₀|⁻¹ ε(R₀)` with `L < 1`. -/
theorem nearField_profile_inverseBorn_stability (k : ℝ) (θ ω : R3) (hω : ‖ω‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX)
    (ha₀ : profileBornAmplitude k θ ω hX η₀ ≠ 0) {c : ℂ}
    (hc : ‖(profileSystem k θ ω hX hR hXsub η₀).G‖ * ‖c‖ <
      sharpContrastRadius (‖profileLeftInverse k θ ω hX η₀‖ *
        ‖(profileSystem k θ ω hX hR hXsub η₀).M‖ * ‖(profileSystem k θ ω hX hR hXsub η₀).u₀‖))
    {r : ℝ} (hr : R < r)
    (hrad : ‖(profileSystem k θ ω hX hR hXsub η₀).G‖ *
        (‖profileLeftInverse k θ ω hX η₀ ((profileSystem k θ ω hX hR hXsub η₀).forwardMap c)‖ +
          ‖profileBornAmplitude k θ ω hX η₀‖⁻¹ *
            profileNearFieldBudget k θ ω hX hR hXsub η₀ c r) <
      sharpDataRadius (‖profileLeftInverse k θ ω hX η₀‖ *
        ‖(profileSystem k θ ω hX hR hXsub η₀).M‖ * ‖(profileSystem k θ ω hX hR hXsub η₀).u₀‖)) :
    let S := profileSystem k θ ω hX hR hXsub η₀
    let u := S.totalField c
    S.totalField c = incidentPlaneWave k θ X + helmholtzVolumeOp k hX hR hXsub (c • η₀) u ∧
    S.forwardMap c = farFieldAmplitude3D k (c • η₀) u ω ∧
    ‖nearFieldNormalized k (c • η₀) u r ω - S.forwardMap c‖ ≤
      profileNearFieldBudget k θ ω hX hR hXsub η₀ c r ∧
    ∃ L : ℝ, L < 1 ∧
      ‖S.invBornSum (profileLeftInverse k θ ω hX η₀) (nearFieldNormalized k (c • η₀) u r ω) - c‖
        ≤ (1 - L)⁻¹ * (‖profileBornAmplitude k θ ω hX η₀‖⁻¹ *
          profileNearFieldBudget k θ ω hX hR hXsub η₀ c r) := by
  intro S u
  set K := profileLeftInverse k θ ω hX η₀
  set a₀ := profileBornAmplitude k θ ω hX η₀
  have hGc : ‖S.G‖ * ‖c‖ < 1 := hc.trans_le (sharpContrastRadius_le_one _)
  have hLS : S.totalField c =
      incidentPlaneWave k θ X + helmholtzVolumeOp k hX hR hXsub (c • η₀) u := by
    have h := S.lippmannSchwinger_eq hGc
    rw [profileSystem_G_apply] at h
    exact h
  have hfwd : S.forwardMap c = farFieldAmplitude3D k (c • η₀) u ω := by
    rw [forwardMap, profileSystem_M_apply]
  have hnear : ‖nearFieldNormalized k (c • η₀) u r ω - S.forwardMap c‖ ≤
      profileNearFieldBudget k θ ω hX hR hXsub η₀ c r := by
    rw [hfwd]
    exact norm_nearFieldNormalized_sub_farField_le k hR.le hXsub (c • η₀) u hω hr
  refine ⟨hLS, hfwd, hnear, ?_⟩
  have hK : ‖K‖ ≤ ‖a₀‖⁻¹ := norm_profileLeftInverse_le k θ ω hX η₀
  have hbud : 0 ≤ profileNearFieldBudget k θ ω hX hR hXsub η₀ c r :=
    (norm_nonneg _).trans hnear
  have hKε : ‖K‖ * profileNearFieldBudget k θ ω hX hR hXsub η₀ c r ≤
      ‖a₀‖⁻¹ * profileNearFieldBudget k θ ω hX hR hXsub η₀ c r :=
    mul_le_mul_of_nonneg_right hK hbud
  have hrad' : ‖S.G‖ * (‖K (S.forwardMap c)‖ +
      ‖K‖ * profileNearFieldBudget k θ ω hX hR hXsub η₀ c r) <
      sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hKε) (norm_nonneg S.G)) hrad
  obtain ⟨_, _, L, hL, hbd⟩ := invBornSum_near_field_stability S K
    (profileLeftInverse_leftInverse k θ ω hX hR hXsub η₀ ha₀) hc hnear hrad'
  exact ⟨L, hL, hbd.trans (mul_le_mul_of_nonneg_left hKε (inv_nonneg.mpr (sub_pos.mpr hL).le))⟩

/-- **The explicit bound applies for every large sensor radius:** if the exact far-field data
lie strictly inside the inverse-Born data radius, then the data-radius hypothesis of
`nearField_profile_inverseBorn_stability` holds for all sufficiently large `R₀`, and the error
budget `ε(R₀)` is `O((R₀ - R)⁻¹)` and tends to `0`. -/
theorem nearField_profile_eventually (k : ℝ) (θ ω : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₀ : SupportedL2 X hX)
    (c : ℂ)
    (hΦ : ‖(profileSystem k θ ω hX hR hXsub η₀).G‖ *
        ‖profileLeftInverse k θ ω hX η₀ ((profileSystem k θ ω hX hR hXsub η₀).forwardMap c)‖ <
      sharpDataRadius (‖profileLeftInverse k θ ω hX η₀‖ *
        ‖(profileSystem k θ ω hX hR hXsub η₀).M‖ * ‖(profileSystem k θ ω hX hR hXsub η₀).u₀‖)) :
    Tendsto (profileNearFieldBudget k θ ω hX hR hXsub η₀ c) atTop (𝓝 0) ∧
    ∀ᶠ r in atTop, ‖(profileSystem k θ ω hX hR hXsub η₀).G‖ *
        (‖profileLeftInverse k θ ω hX η₀ ((profileSystem k θ ω hX hR hXsub η₀).forwardMap c)‖ +
          ‖profileBornAmplitude k θ ω hX η₀‖⁻¹ *
            profileNearFieldBudget k θ ω hX hR hXsub η₀ c r) <
      sharpDataRadius (‖profileLeftInverse k θ ω hX η₀‖ *
        ‖(profileSystem k θ ω hX hR hXsub η₀).M‖ * ‖(profileSystem k θ ω hX hR hXsub η₀).u₀‖) := by
  have hden : Tendsto (fun r : ℝ => 4 * Real.pi * (r - R)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_atTop_add_const_right _ (-R) tendsto_id)
  have hbud : Tendsto (profileNearFieldBudget k θ ω hX hR hXsub η₀ c) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := k ^ 2 * (R + |k| * R ^ 2 / 2) *
      Real.sqrt (volume X).toReal)).div_atTop hden).mul_const ‖c • η₀‖ |>.mul_const
      ‖(profileSystem k θ ω hX hR hXsub η₀).totalField c‖
    simp only [zero_mul] at h
    exact h
  refine ⟨hbud, ?_⟩
  have hlim : Tendsto (fun r : ℝ => ‖(profileSystem k θ ω hX hR hXsub η₀).G‖ *
      (‖profileLeftInverse k θ ω hX η₀ ((profileSystem k θ ω hX hR hXsub η₀).forwardMap c)‖ +
        ‖profileBornAmplitude k θ ω hX η₀‖⁻¹ *
          profileNearFieldBudget k θ ω hX hR hXsub η₀ c r)) atTop
      (𝓝 (‖(profileSystem k θ ω hX hR hXsub η₀).G‖ *
        (‖profileLeftInverse k θ ω hX η₀ ((profileSystem k θ ω hX hR hXsub η₀).forwardMap c)‖ +
          ‖profileBornAmplitude k θ ω hX η₀‖⁻¹ * 0))) :=
    ((hbud.const_mul _).const_add _).const_mul _
  rw [mul_zero, add_zero] at hlim
  exact hlim.eventually (gt_mem_nhds hΦ)

/-- Small strengths satisfy both inverse-Born hypotheses, for any one-parameter
Lippmann–Schwinger system. -/
theorem exists_small_strength {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [CompleteSpace U] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : LippmannSchwingerSystem ℂ ℂ U F) (K : F →L[ℂ] ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖S.G‖ * ‖c‖ < sharpContrastRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) ∧
      ‖S.G‖ * ‖K (S.forwardMap c)‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) := by
  set g := ‖S.G‖
  set r₀ := ‖K‖ * ‖S.M‖ * ‖S.u₀‖
  have hg : 0 ≤ g := norm_nonneg S.G
  have hr₀ : 0 ≤ r₀ := by positivity
  have hρc := sharpContrastRadius_pos hr₀
  have hρd := sharpDataRadius_pos hr₀
  set m := min (min (sharpContrastRadius r₀) (sharpDataRadius r₀)) 1
  have hm : 0 < m := lt_min (lt_min hρc hρd) one_pos
  have hmc : m ≤ sharpContrastRadius r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hmd : m ≤ sharpDataRadius r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  set t : ℝ := m / (4 * (g + 1) * (r₀ + 1))
  have ht : 0 < t := by positivity
  have hgt : g * t ≤ m / 4 := by
    have h1 : g * t = m / 4 * (g / (g + 1)) * (1 / (r₀ + 1)) := by
      simp only [t]; field_simp
    have h2 : g / (g + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h3 : 1 / (r₀ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [h1]
    calc m / 4 * (g / (g + 1)) * (1 / (r₀ + 1)) ≤ m / 4 * 1 * 1 := by gcongr
      _ = m / 4 := by ring
  have hgr : g * (2 * r₀ * t) ≤ m / 2 := by
    have h1 : g * (2 * r₀ * t) = m / 2 * (g / (g + 1)) * (r₀ / (r₀ + 1)) := by
      simp only [t]; field_simp; ring
    have h2 : g / (g + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h3 : r₀ / (r₀ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [h1]
    calc m / 2 * (g / (g + 1)) * (r₀ / (r₀ + 1)) ≤ m / 2 * 1 * 1 := by gcongr
      _ = m / 2 := by ring
  refine ⟨(t : ℂ), Complex.ofReal_ne_zero.mpr ht.ne', ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    linarith
  · have hct : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hgt1 : g * ‖(t : ℂ)‖ < 1 := by rw [hct]; linarith
    have hu := S.norm_totalField_le hgt1
    rw [hct] at hu
    have hu2 : ‖S.totalField (t : ℂ)‖ ≤ 2 * ‖S.u₀‖ := by
      refine hu.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg S.u₀]
    have hKΦ : ‖K (S.forwardMap (t : ℂ))‖ ≤ 2 * r₀ * t := by
      calc ‖K (S.forwardMap (t : ℂ))‖ ≤ ‖K‖ * ‖S.forwardMap (t : ℂ)‖ := K.le_opNorm _
        _ ≤ ‖K‖ * (‖S.M‖ * t * ‖S.totalField (t : ℂ)‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [forwardMap]
            refine ((S.M (t : ℂ)).le_opNorm _).trans ?_
            have h := mul_le_mul_of_nonneg_right (S.M.le_opNorm (t : ℂ))
              (norm_nonneg (S.totalField (t : ℂ)))
            rwa [hct] at h
        _ ≤ ‖K‖ * (‖S.M‖ * t * (2 * ‖S.u₀‖)) := by gcongr
        _ = 2 * r₀ * t := by simp only [r₀]; ring
    calc g * ‖K (S.forwardMap (t : ℂ))‖ ≤ g * (2 * r₀ * t) := mul_le_mul_of_nonneg_left hKΦ hg
      _ ≤ m / 2 := hgr
      _ < sharpDataRadius r₀ := by linarith

/-- The Born datum of the unit-ball indicator in forward direction: `a₀ = k² vol(X) / (4π)`. -/
theorem profileBornAmplitude_indicator_forward (k : ℝ) (ω : R3) {X : Set R3}
    (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) :
    profileBornAmplitude k ω ω hX (SuperEwaldWitnesses.supportedIndicator X hX hXfin) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ((volume X).toReal : ℂ) := by
  unfold profileBornAmplitude farFieldAmplitude3D
  congr 1
  have hcongr : (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        (((SuperEwaldWitnesses.supportedIndicator X hX hXfin : SupportedL2 X hX) : L2R 3) y *
          (incidentPlaneWave k ω X) y))
      =ᵐ[(volume : Measure R3).restrict X] fun _ => (1 : ℂ) := by
    have h1 : (((SuperEwaldWitnesses.supportedIndicator X hX hXfin : SupportedL2 X hX) :
        L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator fun _ => (1 : ℂ) :=
      (memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).coeFn_toLp
    filter_upwards [ae_restrict_of_ae h1, incidentPlaneWave_coeFn k ω X,
      ae_restrict_mem hX] with y hy1 hy2 hyX
    rw [hy1, hy2, Set.indicator_of_mem hyX, one_mul, planeWaveFun, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero]
  rw [integral_congr_ae hcongr, integral_const, Complex.real_smul, mul_one]
  simp [Measure.real]

/-- **Non-vacuity witness.** For every wavenumber `k ≠ 0`, every unit direction `ω`, and every
measurable scatterer `X ⊆ closedBall 0 R` of positive volume, take the indicator profile
`η₀ = 1_X` in forward illumination `θ = ω`. The Born datum `a₀ = k² vol(X) / (4π)` is nonzero,
so the explicit left inverse exists, and there is a nonzero strength `c` with `c η₀` in the
critical ball whose near-field data satisfy every hypothesis of
`nearField_profile_inverseBorn_stability` for all sufficiently large `R₀`. -/
theorem nearField_profile_nonvacuous {k : ℝ} (hk : k ≠ 0) {ω : R3} {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hXpos : 0 < volume X) :
    let hXfin : volume X ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
    let η₀ := SuperEwaldWitnesses.supportedIndicator X hX hXfin
    η₀ ≠ 0 ∧ profileBornAmplitude k ω ω hX η₀ ≠ 0 ∧
      ∃ c : ℂ, c ≠ 0 ∧
        ‖(profileSystem k ω ω hX hR hXsub η₀).G‖ * ‖c‖ <
          sharpContrastRadius (‖profileLeftInverse k ω ω hX η₀‖ *
            ‖(profileSystem k ω ω hX hR hXsub η₀).M‖ *
            ‖(profileSystem k ω ω hX hR hXsub η₀).u₀‖) ∧
        ∀ᶠ r in atTop, R < r ∧ ‖(profileSystem k ω ω hX hR hXsub η₀).G‖ *
          (‖profileLeftInverse k ω ω hX η₀
              ((profileSystem k ω ω hX hR hXsub η₀).forwardMap c)‖ +
            ‖profileBornAmplitude k ω ω hX η₀‖⁻¹ *
              profileNearFieldBudget k ω ω hX hR hXsub η₀ c r) <
          sharpDataRadius (‖profileLeftInverse k ω ω hX η₀‖ *
            ‖(profileSystem k ω ω hX hR hXsub η₀).M‖ *
            ‖(profileSystem k ω ω hX hR hXsub η₀).u₀‖) := by
  intro hXfin η₀
  have ha₀ : profileBornAmplitude k ω ω hX η₀ ≠ 0 := by
    rw [profileBornAmplitude_indicator_forward]
    have h1 : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have h2 : (((volume X).toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hXpos.ne' hXfin).ne'
    exact mul_ne_zero h1 h2
  obtain ⟨c, hc0, hc, hΦ⟩ := exists_small_strength (profileSystem k ω ω hX hR hXsub η₀)
    (profileLeftInverse k ω ω hX η₀)
  exact ⟨SuperEwaldWitnesses.supportedIndicator_ne_zero X hX hXpos hXfin, ha₀, c, hc0, hc,
    (eventually_gt_atTop R).and (nearField_profile_eventually k ω ω hX hR hXsub η₀ c hΦ).2⟩

/-- The witness hypotheses are met by the unit ball, `k = 1`, `ω = e₀`. -/
theorem nearField_profile_nonvacuous_unitBall :
    ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3)‖ = 1 ∧
      0 < volume (Metric.closedBall (0 : R3) 1) :=
  ⟨by simp, measure_closedBall_pos volume _ one_pos⟩

end ProfileNearField

end MathlibExt.Analysis.Scattering.NearFieldSphericalHarmonicTomography3D
