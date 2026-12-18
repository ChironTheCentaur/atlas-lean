/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

/-!
# Ewald sphere to Radon: the high-frequency limit of 3D Born diffraction tomography

In first-order Born diffraction tomography at wavenumber `k` with incident direction `θ`, the far
field in direction `ω` samples the Fourier transform of the contrast `η` at `k(ω - θ)`, a point of
the Ewald sphere `{ζ | ‖ζ + kθ‖ = k}`. As `k → ∞` the sphere flattens onto the plane `θ⊥`, and by
the Fourier slice theorem the data become the Fourier transform of the parallel-beam (X-ray / Radon)
projection of `η` along `θ`. This file makes that limit quantitative.

## Main results

* Geometry (`ewaldSphere3D`, `ewaldLift`): algebraic form `‖ζ‖² + 2k⟪ζ, θ⟫ = 0`, exact height
  `⟪ζ, θ⟫ = -‖ζ‖²/(2k)` and the sphere-to-plane bound `R²/(2k)` on balls, far-field
  parametrisation `ζ = k(ω - θ)` (both directions). The lift
  `ζ_E(k, θ, ξ) = ξ + (√(k² - ‖ξ‖²) - k)θ` lies on the sphere for `ξ ⊥ θ`, `‖ξ‖ ≤ k`, projects to
  `ξ`, is the unique such point with `⟪ζ, θ⟫ ≥ -k`, is the far field in the unit direction
  `ewaldDir k θ ξ`, and has defect `‖ζ_E - ξ‖ = k - √(k² - ‖ξ‖²)` with
  `‖ξ‖²/(2k) ≤ ‖ζ_E - ξ‖ ≤ ‖ξ‖²/k` (the upper bound for every `ξ`).
* Born data (`bornDatum`, `bornFarField`): `D(ζ) = ∫ e^{-i⟪ζ, y⟫} η(y) dy = 𝓕η(ζ/(2π))` with
  Mathlib's `𝓕` (`e^{-2πi⟪x, w⟫}`); Lipschitz bound `‖ζ - ζ'‖ M₁(η)`, `M₁(η) = ∫ ‖y‖ ‖η(y)‖`;
  high-frequency rate `‖ξ‖² M₁(η)/k`, equivalently `4π² ‖w‖² M₁(η)/k` in the variable `w = ξ/(2π)`.
* Radon limit (`xraySlice`): the parallel-beam projection `xray` and the slab form of the Fourier
  slice theorem `fourier_eq_slab_xray` are imported from O4 (#641, carried unchanged). For
  continuous compactly supported `η`: `D(ξ) = xraySlice η θ (ξ/(2π))` for `ξ ⊥ θ`, the rate
  `‖ξ‖² M₁(η)/k ≤ ‖ξ‖² R ‖η‖₁/k` to that slice, the limit, and uniqueness of `η` from data whose
  difference vanishes as `k → ∞`.
* Band-limited reconstruction (`bandRecon`, `ewaldRecon`): reading the band `‖w‖ ≤ B` from
  one Born datum per frequency (incident direction `perpDir w ⊥ w`, measurable), the error is
  `≤ 4π² B² M₁(η)/k · |B(0, B)|`; band-limited inversion tends to `η(x)` as `B → ∞`
  (`𝓕η ∈ L¹`), so the reconstruction converges along any schedule with `n⁵/k_n → 0`, e.g.
  `k_n = 8(n+1)⁶`, which also keeps every datum used on its Ewald sphere (`2πn ≤ k_n`).
* `ewaldToRadonHighFreqLimit3D` collects the main statements.

## Scope

Born level only: the data are the first-order Born integrals, not the exact Lippmann–Schwinger far
field (the Born remainder is a separate estimate). The reconstruction is direct Fourier inversion
of slice data on a band; the filtered back-projection formula over `S²` (ramp filter, back-
projection integral over directions) is not formalized, and neither is a noise analysis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D

open MeasureTheory Complex Real FourierTransform Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

section Geometry

/-- The Ewald sphere of incident direction `θ` at wavenumber `k`: `{ξ | ‖ξ + kθ‖ = |k|}`. -/
def ewaldSphere3D (k : ℝ) (θ : E3) : Set E3 := {ξ | ‖ξ + k • θ‖ = |k|}

/-- The Ewald lift of a transverse frequency: `ζ_E(k, θ, ξ) = ξ + (√(k² - ‖ξ‖²) - k) θ`. -/
def ewaldLift (k : ℝ) (θ ξ : E3) : E3 := ξ + (√(k ^ 2 - ‖ξ‖ ^ 2) - k) • θ

theorem norm_add_smul_unit_sq {θ : E3} (hθ : ‖θ‖ = 1) (ξ : E3) (c : ℝ) :
    ‖ξ + c • θ‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * c * ⟪ξ, θ⟫ + c ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, hθ, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- Algebraic form of the Ewald sphere: `ξ ∈ S_k(θ) ↔ ‖ξ‖² + 2k⟪ξ, θ⟫ = 0`. -/
theorem mem_ewaldSphere3D_iff {k : ℝ} {θ : E3} (hθ : ‖θ‖ = 1) (ξ : E3) :
    ξ ∈ ewaldSphere3D k θ ↔ ‖ξ‖ ^ 2 + 2 * k * ⟪ξ, θ⟫ = 0 := by
  simp only [ewaldSphere3D, Set.mem_ofPred_eq]
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg k), sq_abs, norm_add_smul_unit_sq hθ]
  constructor <;> intro h <;> linarith

theorem zero_mem_ewaldSphere3D (k : ℝ) {θ : E3} (hθ : ‖θ‖ = 1) : (0 : E3) ∈ ewaldSphere3D k θ := by
  rw [mem_ewaldSphere3D_iff hθ]; simp

/-- Exact height of an Ewald-sphere point above the plane `θ⊥`: `⟪ζ, θ⟫ = -‖ζ‖²/(2k)`. -/
theorem inner_eq_of_mem_ewaldSphere3D {k : ℝ} (hk : k ≠ 0) {θ ζ : E3} (hθ : ‖θ‖ = 1)
    (hζ : ζ ∈ ewaldSphere3D k θ) : ⟪ζ, θ⟫ = -‖ζ‖ ^ 2 / (2 * k) := by
  rw [mem_ewaldSphere3D_iff hθ] at hζ
  field_simp
  linarith

/-- **Sphere to plane**: on a ball of radius `R` the Ewald sphere lies within `R²/(2k)` of `θ⊥`. -/
theorem abs_inner_le_of_mem_ewaldSphere3D {k R : ℝ} (hk : 0 < k) {θ ζ : E3} (hθ : ‖θ‖ = 1)
    (hζ : ζ ∈ ewaldSphere3D k θ) (hR : ‖ζ‖ ≤ R) : |⟪ζ, θ⟫| ≤ R ^ 2 / (2 * k) := by
  rw [inner_eq_of_mem_ewaldSphere3D hk.ne' hθ hζ, abs_div, abs_neg, abs_of_nonneg (by positivity),
    abs_of_pos (by positivity)]
  gcongr

/-- Far-field parametrisation: `k(ω - θ)` lies on the Ewald sphere for every unit `ω`. -/
theorem smul_sub_mem_ewaldSphere3D (k : ℝ) {θ ω : E3} (hω : ‖ω‖ = 1) :
    k • (ω - θ) ∈ ewaldSphere3D k θ := by
  simp only [ewaldSphere3D, Set.mem_ofPred_eq, smul_sub, sub_add_cancel, norm_smul, hω, mul_one,
    Real.norm_eq_abs]

/-- Every point of the Ewald sphere is a far-field frequency `k(ω - θ)` with `‖ω‖ = 1`. -/
theorem exists_eq_smul_sub_of_mem {k : ℝ} (hk : 0 < k) {θ ζ : E3}
    (hζ : ζ ∈ ewaldSphere3D k θ) : ∃ ω : E3, ‖ω‖ = 1 ∧ ζ = k • (ω - θ) := by
  refine ⟨k⁻¹ • (ζ + k • θ), ?_, ?_⟩
  · rw [norm_smul, hζ, norm_inv, Real.norm_eq_abs, inv_mul_cancel₀ (abs_pos.2 hk.ne').ne']
  · rw [smul_add, smul_smul, inv_mul_cancel₀ hk.ne', one_smul, add_sub_cancel_right, smul_smul,
      mul_inv_cancel₀ hk.ne', one_smul]

theorem inner_ewaldLift {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) (k : ℝ) :
    ⟪ewaldLift k θ ξ, θ⟫ = √(k ^ 2 - ‖ξ‖ ^ 2) - k := by
  rw [ewaldLift, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hθ, hξ]
  simp

/-- The projection of the lift onto `θ⊥` is the transverse frequency itself. -/
theorem ewaldLift_sub_proj {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) (k : ℝ) :
    ewaldLift k θ ξ - ⟪ewaldLift k θ ξ, θ⟫ • θ = ξ := by
  rw [inner_ewaldLift hθ hξ, ewaldLift, add_sub_cancel_right]

theorem sqrt_sub_le_self {k : ℝ} (hk : 0 ≤ k) (s : ℝ) : √(k ^ 2 - s ^ 2) ≤ k := by
  calc √(k ^ 2 - s ^ 2) ≤ √(k ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = k := Real.sqrt_sq hk

/-- The lift lies on the Ewald sphere whenever `ξ ⊥ θ` and `‖ξ‖ ≤ k`. -/
theorem ewaldLift_mem {k : ℝ} (hk : 0 ≤ k) {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0)
    (hs : ‖ξ‖ ≤ k) : ewaldLift k θ ξ ∈ ewaldSphere3D k θ := by
  rw [mem_ewaldSphere3D_iff hθ, inner_ewaldLift hθ hξ, ewaldLift, norm_add_smul_unit_sq hθ, hξ]
  have h0 : 0 ≤ k ^ 2 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hr := Real.sq_sqrt h0
  nlinarith

/-- Uniqueness of the forward lift: an Ewald-sphere point above `ξ` with `⟪ζ, θ⟫ ≥ -k` is `ζ_E`. -/
theorem eq_ewaldLift_of_mem {k : ℝ} {θ ξ ζ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0)
    (hζ : ζ ∈ ewaldSphere3D k θ) (hproj : ζ - ⟪ζ, θ⟫ • θ = ξ) (hfwd : -k ≤ ⟪ζ, θ⟫) :
    ζ = ewaldLift k θ ξ := by
  set c := ⟪ζ, θ⟫ with hc
  have hζξ : ζ = ξ + c • θ := by rw [← hproj, sub_add_cancel]
  rw [mem_ewaldSphere3D_iff hθ, hζξ, norm_add_smul_unit_sq hθ, hξ, inner_add_left, hξ,
    inner_smul_left, real_inner_self_eq_norm_sq, hθ] at hζ
  simp only [conj_trivial, one_pow, mul_one, zero_add, mul_zero, add_zero] at hζ
  have hsq : (c + k) ^ 2 = k ^ 2 - ‖ξ‖ ^ 2 := by nlinarith
  have hck : √(k ^ 2 - ‖ξ‖ ^ 2) = c + k := by
    rw [← hsq, Real.sqrt_sq (by linarith)]
  rw [hζξ, ewaldLift, hck, add_sub_cancel_right]

/-- Exact Ewald defect: `‖ζ_E - ξ‖ = k - √(k² - ‖ξ‖²)`. -/
theorem norm_ewaldLift_sub {k : ℝ} (hk : 0 ≤ k) {θ : E3} (hθ : ‖θ‖ = 1) (ξ : E3) :
    ‖ewaldLift k θ ξ - ξ‖ = k - √(k ^ 2 - ‖ξ‖ ^ 2) := by
  rw [ewaldLift, add_sub_cancel_left, norm_smul, hθ, mul_one, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [sqrt_sub_le_self hk ‖ξ‖])]
  ring

/-- **High-frequency rate**: `‖ζ_E - ξ‖ ≤ ‖ξ‖²/k` for every `ξ` (no `‖ξ‖ ≤ k` needed). -/
theorem norm_ewaldLift_sub_le {k : ℝ} (hk : 0 < k) {θ : E3} (hθ : ‖θ‖ = 1) (ξ : E3) :
    ‖ewaldLift k θ ξ - ξ‖ ≤ ‖ξ‖ ^ 2 / k := by
  rw [norm_ewaldLift_sub hk.le hθ, le_div_iff₀ hk]
  set r := √(k ^ 2 - ‖ξ‖ ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrk : r ≤ k := sqrt_sub_le_self hk.le _
  rcases le_total 0 (k ^ 2 - ‖ξ‖ ^ 2) with h | h
  · have hr := Real.sq_sqrt h
    nlinarith
  · nlinarith

/-- **Sharpness**: for `‖ξ‖ ≤ k` the defect is at least `‖ξ‖²/(2k)`. -/
theorem le_norm_ewaldLift_sub {k : ℝ} (hk : 0 < k) {θ : E3} (hθ : ‖θ‖ = 1) {ξ : E3}
    (hs : ‖ξ‖ ≤ k) : ‖ξ‖ ^ 2 / (2 * k) ≤ ‖ewaldLift k θ ξ - ξ‖ := by
  rw [norm_ewaldLift_sub hk.le hθ, div_le_iff₀ (by positivity)]
  have h0 : 0 ≤ k ^ 2 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hr := Real.sq_sqrt h0
  nlinarith [sq_nonneg (k - √(k ^ 2 - ‖ξ‖ ^ 2))]

/-- The Ewald lift converges to the transverse frequency as `k → ∞`. -/
theorem tendsto_ewaldLift {θ : E3} (hθ : ‖θ‖ = 1) (ξ : E3) :
    Tendsto (fun k : ℝ => ewaldLift k θ ξ) atTop (𝓝 ξ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun k : ℝ => ‖ξ‖ ^ 2 / k)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := ‖ξ‖ ^ 2)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact norm_ewaldLift_sub_le hk hθ ξ

/-- Outgoing far-field direction realising the lift: `ω_E = k⁻¹ ξ + k⁻¹ √(k² - ‖ξ‖²) θ`. -/
def ewaldDir (k : ℝ) (θ ξ : E3) : E3 := k⁻¹ • ξ + (k⁻¹ * √(k ^ 2 - ‖ξ‖ ^ 2)) • θ

theorem ewaldLift_eq_smul_sub {k : ℝ} (hk : k ≠ 0) (θ ξ : E3) :
    ewaldLift k θ ξ = k • (ewaldDir k θ ξ - θ) := by
  rw [ewaldDir, ewaldLift, smul_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul,
    ← mul_assoc, mul_inv_cancel₀ hk, one_mul, add_sub_assoc, ← sub_smul]

theorem norm_ewaldDir {k : ℝ} (hk : 0 < k) {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0)
    (hs : ‖ξ‖ ≤ k) : ‖ewaldDir k θ ξ‖ = 1 := by
  have h0 : 0 ≤ k ^ 2 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hr := Real.sq_sqrt h0
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ewaldDir, norm_add_smul_unit_sq hθ,
    inner_smul_left, hξ, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk, mul_pow, mul_pow, hr]
  field_simp
  ring

end Geometry

section Born

/-- First Born datum in wavenumber units: `D(ζ) = ∫ e^{-i⟪ζ, y⟫} η(y) dy`. The Born far field of
incident direction `θ` observed in direction `ω` at wavenumber `k` is `D(k(ω - θ))`, up to the
prefactor `k²/(4π)` that does not enter the limit. -/
def bornDatum (η : E3 → ℂ) (ζ : E3) : ℂ := ∫ y, Complex.exp (-(↑⟪ζ, y⟫ * I)) * η y

/-- Born far field at wavenumber `k`, incident direction `θ`, outgoing direction `ω`. -/
def bornFarField (η : E3 → ℂ) (k : ℝ) (ω θ : E3) : ℂ := bornDatum η (k • (ω - θ))

/-- **The `2π` pin**: with Mathlib's `𝓕 f(w) = ∫ e^{-2πi⟪v, w⟫} f(v) dv`, the Born datum at the
wavenumber-unit frequency `ζ` is `𝓕η(ζ/(2π))`. -/
theorem bornDatum_eq_fourier (η : E3 → ℂ) (ζ : E3) :
    bornDatum η ζ = 𝓕 η ((2 * π)⁻¹ • ζ) := by
  rw [bornDatum, Real.fourier_eq]
  congr 1
  funext y
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_smul_right, real_inner_comm]
  congr 2
  push_cast
  field_simp

theorem bornFarField_eq_fourier (η : E3 → ℂ) (k : ℝ) (ω θ : E3) :
    bornFarField η k ω θ = 𝓕 η ((k / (2 * π)) • (ω - θ)) := by
  rw [bornFarField, bornDatum_eq_fourier, smul_smul, inv_mul_eq_div]

theorem fourier_eq_bornDatum (η : E3 → ℂ) (w : E3) :
    𝓕 η w = bornDatum η ((2 * π) • w) := by
  rw [bornDatum_eq_fourier, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

theorem norm_exp_neg_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp (-(↑a * I)) - Complex.exp (-(↑b * I))‖ ≤ |a - b| := by
  have h : Complex.exp (-(↑a * I)) - Complex.exp (-(↑b * I)) =
      Complex.exp (-(↑b * I)) * (Complex.exp (I * ↑(b - a)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, show -(↑b * I) = ↑(-b) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_sub_comm]

theorem continuous_bornDatum {η : E3 → ℂ} (hη : Integrable η) : Continuous (bornDatum η) := by
  have h : Continuous (𝓕 η) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hη
  have he : bornDatum η = fun ζ => 𝓕 η ((2 * π)⁻¹ • ζ) := funext (bornDatum_eq_fourier η)
  rw [he]
  exact h.comp (continuous_const_smul _)

theorem integrable_exp_mul {η : E3 → ℂ} (hη : Integrable η) (ζ : E3) :
    Integrable fun y => Complex.exp (-(↑⟪ζ, y⟫ * I)) * η y := by
  refine hη.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [show -(↑⟪ζ, y⟫ * I) = ↑(-⟪ζ, y⟫) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem norm_bornDatum_le (η : E3 → ℂ) (ζ : E3) : ‖bornDatum η ζ‖ ≤ ∫ y, ‖η y‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext y
  rw [norm_mul, show -(↑⟪ζ, y⟫ * I) = ↑(-⟪ζ, y⟫) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- First moment `M₁(η) = ∫ ‖y‖ ‖η(y)‖ dy`. -/
def firstMoment (η : E3 → ℂ) : ℝ := ∫ y, ‖y‖ * ‖η y‖

theorem firstMoment_nonneg (η : E3 → ℂ) : 0 ≤ firstMoment η :=
  integral_nonneg fun _ => by positivity

/-- **Lipschitz bound** of the Born datum: `‖D(ζ) - D(ζ')‖ ≤ ‖ζ - ζ'‖ M₁(η)`. -/
theorem norm_bornDatum_sub_le {η : E3 → ℂ} (hη : Integrable η)
    (h1 : Integrable fun y => ‖y‖ * ‖η y‖) (ζ ζ' : E3) :
    ‖bornDatum η ζ - bornDatum η ζ'‖ ≤ ‖ζ - ζ'‖ * firstMoment η := by
  rw [bornDatum, bornDatum, ← integral_sub (integrable_exp_mul hη ζ) (integrable_exp_mul hη ζ'),
    firstMoment, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h1.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [← sub_mul, norm_mul, ← mul_assoc]
  gcongr
  refine (norm_exp_neg_mul_I_sub_le _ _).trans ?_
  rw [← inner_sub_left]
  exact abs_real_inner_le_norm _ _

/-- **High-frequency rate in wavenumber units**: the Born datum at the Ewald lift is within
`‖ξ‖² M₁(η) / k` of the datum at the transverse frequency `ξ`. -/
theorem norm_bornDatum_ewaldLift_sub_le {η : E3 → ℂ} (hη : Integrable η)
    (h1 : Integrable fun y => ‖y‖ * ‖η y‖) {k : ℝ} (hk : 0 < k) {θ : E3} (hθ : ‖θ‖ = 1)
    (ξ : E3) :
    ‖bornDatum η (ewaldLift k θ ξ) - bornDatum η ξ‖ ≤ ‖ξ‖ ^ 2 / k * firstMoment η :=
  (norm_bornDatum_sub_le hη h1 _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ewaldLift_sub_le hk hθ ξ) (firstMoment_nonneg η))

/-- **High-frequency rate in Mathlib's Fourier variable** `w = ξ/(2π)`: the constant carries
`4π²`, i.e. `‖𝓕η(ζ_E(k, θ, 2πw)/(2π)) - 𝓕η(w)‖ ≤ 4π² ‖w‖² M₁(η) / k`. -/
theorem norm_fourier_ewaldLift_sub_le {η : E3 → ℂ} (hη : Integrable η)
    (h1 : Integrable fun y => ‖y‖ * ‖η y‖) {k : ℝ} (hk : 0 < k) {θ : E3} (hθ : ‖θ‖ = 1)
    (w : E3) :
    ‖𝓕 η ((2 * π)⁻¹ • ewaldLift k θ ((2 * π) • w)) - 𝓕 η w‖ ≤
      4 * π ^ 2 * ‖w‖ ^ 2 / k * firstMoment η := by
  rw [← bornDatum_eq_fourier, fourier_eq_bornDatum]
  refine (norm_bornDatum_ewaldLift_sub_le hη h1 hk hθ _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

theorem tendsto_bornDatum_ewaldLift {η : E3 → ℂ} (hη : Integrable η) {θ : E3} (hθ : ‖θ‖ = 1)
    (ξ : E3) : Tendsto (fun k : ℝ => bornDatum η (ewaldLift k θ ξ)) atTop (𝓝 (bornDatum η ξ)) :=
  ((continuous_bornDatum hη).tendsto ξ).comp (tendsto_ewaldLift hθ ξ)

/-- The lift datum is a genuine Born far field: for `ξ ⊥ θ`, `‖ξ‖ ≤ k`, it is the far field in
the unit direction `ω_E = ewaldDir k θ ξ`. -/
theorem bornFarField_ewaldDir (η : E3 → ℂ) {k : ℝ} (hk : 0 < k) {θ ξ : E3} (hθ : ‖θ‖ = 1)
    (hξ : ⟪ξ, θ⟫ = 0) (hs : ‖ξ‖ ≤ k) :
    ‖ewaldDir k θ ξ‖ = 1 ∧ bornFarField η k (ewaldDir k θ ξ) θ = bornDatum η (ewaldLift k θ ξ) :=
  ⟨norm_ewaldDir hk hθ hξ hs, by rw [bornFarField, ← ewaldLift_eq_smul_sub hk.ne']⟩

end Born

section Radon

/-- Fourier slice of the parallel-beam projection `xray η θ` (O4 #641), in Mathlib's convention:
`∫_{0 ≤ ⟪x, θ⟫ ≤ 1} e^{-2πi⟪x, w⟫} (Xη)(θ, x) dx`. For `w ⊥ θ` this is the 2D Fourier transform
of the projection onto `θ⊥`, written over a unit slab to avoid a measure on the plane. -/
def xraySlice (η : E3 → ℂ) (θ w : E3) : ℂ :=
  ∫ x, Set.indicator {x : E3 | ⟪x, θ⟫ ∈ Set.Icc (0 : ℝ) 1} (fun x => 𝐞 (-⟪x, w⟫) • xray η θ x) x

/-- **Born datum on the plane `θ⊥` = Fourier slice of the X-ray projection** (`2π` pinned):
`D(ξ) = slice(θ, ξ/(2π))` for `ξ ⊥ θ`. Uses `fourier_eq_slab_xray` from O4 #641. -/
theorem bornDatum_eq_xraySlice {η : E3 → ℂ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) :
    bornDatum η ξ = xraySlice η θ ((2 * π)⁻¹ • ξ) := by
  rw [bornDatum_eq_fourier, xraySlice, fourier_eq_slab_xray hη hηc hθ]
  rw [inner_smul_right, real_inner_comm, hξ, mul_zero]

theorem integrable_norm_mul_of_compact {η : E3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) : Integrable fun y : E3 => ‖y‖ * ‖η y‖ := by
  refine (continuous_norm.mul hη.norm).integrable_of_hasCompactSupport ?_
  exact (hηc.norm).mul_left

/-- For `η` supported in `closedBall 0 R`, `M₁(η) ≤ R ‖η‖₁`. -/
theorem firstMoment_le {η : E3 → ℂ} (hη : Integrable η) {R : ℝ}
    (hR : ∀ y, η y ≠ 0 → ‖y‖ ≤ R) (h1 : Integrable fun y : E3 => ‖y‖ * ‖η y‖) :
    firstMoment η ≤ R * ∫ y, ‖η y‖ := by
  rw [firstMoment, ← integral_const_mul]
  refine integral_mono h1 (hη.norm.const_mul R) fun y => ?_
  by_cases hy : η y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_right (hR y hy) (norm_nonneg _)

/-- **Ewald → Radon, quantitative**: for continuous compactly supported `η`, unit `θ`, `ξ ⊥ θ`
and `k > 0`, the Born datum at the Ewald lift is within `‖ξ‖² M₁(η)/k` of the Fourier slice of the
X-ray projection at `ξ/(2π)`. -/
theorem norm_bornDatum_ewaldLift_sub_xraySlice_le {η : E3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) {k : ℝ} (hk : 0 < k) {θ ξ : E3} (hθ : ‖θ‖ = 1)
    (hξ : ⟪ξ, θ⟫ = 0) :
    ‖bornDatum η (ewaldLift k θ ξ) - xraySlice η θ ((2 * π)⁻¹ • ξ)‖ ≤
      ‖ξ‖ ^ 2 / k * firstMoment η := by
  rw [← bornDatum_eq_xraySlice hη hηc hθ hξ]
  exact norm_bornDatum_ewaldLift_sub_le (hη.integrable_of_hasCompactSupport hηc)
    (integrable_norm_mul_of_compact hη hηc) hk hθ ξ

/-- Same bound with the explicit support constant: `‖ξ‖² R ‖η‖₁ / k` for `supp η ⊆ B(0, R)`. -/
theorem norm_bornDatum_ewaldLift_sub_xraySlice_le_of_support {η : E3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) {R : ℝ} (hR : ∀ y, η y ≠ 0 → ‖y‖ ≤ R) {k : ℝ} (hk : 0 < k)
    {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) :
    ‖bornDatum η (ewaldLift k θ ξ) - xraySlice η θ ((2 * π)⁻¹ • ξ)‖ ≤
      ‖ξ‖ ^ 2 * R * (∫ y, ‖η y‖) / k := by
  refine (norm_bornDatum_ewaldLift_sub_xraySlice_le hη hηc hk hθ hξ).trans ?_
  have h := firstMoment_le (hη.integrable_of_hasCompactSupport hηc) hR
    (integrable_norm_mul_of_compact hη hηc)
  calc ‖ξ‖ ^ 2 / k * firstMoment η ≤ ‖ξ‖ ^ 2 / k * (R * ∫ y, ‖η y‖) := by gcongr
    _ = ‖ξ‖ ^ 2 * R * (∫ y, ‖η y‖) / k := by ring

/-- **Ewald → Radon, limit**: as `k → ∞` the Born datum at the Ewald lift converges to the Fourier
slice of the parallel-beam projection. -/
theorem tendsto_bornDatum_ewaldLift_xraySlice {η : E3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) :
    Tendsto (fun k : ℝ => bornDatum η (ewaldLift k θ ξ)) atTop
      (𝓝 (xraySlice η θ ((2 * π)⁻¹ • ξ))) := by
  rw [← bornDatum_eq_xraySlice hη hηc hθ hξ]
  exact tendsto_bornDatum_ewaldLift (hη.integrable_of_hasCompactSupport hηc) hθ ξ

/-- The same limit stated with physical far fields: outgoing direction `ω_E(k)` (unit for
`k ≥ ‖ξ‖`), wavenumber `k → ∞`. -/
theorem tendsto_bornFarField_xraySlice {η : E3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) :
    Tendsto (fun k : ℝ => bornFarField η k (ewaldDir k θ ξ) θ) atTop
      (𝓝 (xraySlice η θ ((2 * π)⁻¹ • ξ))) := by
  refine (tendsto_bornDatum_ewaldLift_xraySlice hη hηc hθ hξ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [bornFarField, ← ewaldLift_eq_smul_sub hk.ne']

/-- **Uniqueness from high-frequency Born data**: if the Born data of two continuous compactly
supported contrasts become indistinguishable as `k → ∞` at every Ewald lift, they coincide. -/
theorem eq_of_tendsto_bornDatum_ewaldLift_sub {η₁ η₂ : E3 → ℂ} (h₁ : Continuous η₁)
    (h₁c : HasCompactSupport η₁) (h₂ : Continuous η₂) (h₂c : HasCompactSupport η₂)
    (h : ∀ θ ξ : E3, ‖θ‖ = 1 → ⟪ξ, θ⟫ = 0 → Tendsto
      (fun k : ℝ => bornDatum η₁ (ewaldLift k θ ξ) - bornDatum η₂ (ewaldLift k θ ξ)) atTop (𝓝 0)) :
    η₁ = η₂ := by
  have i₁ : Integrable η₁ := h₁.integrable_of_hasCompactSupport h₁c
  have i₂ : Integrable η₂ := h₂.integrable_of_hasCompactSupport h₂c
  refine eq_of_fourier_eq h₁ h₂ i₁ i₂ fun w => ?_
  obtain ⟨θ, hθ, hθξ, -⟩ := exists_unit_perp ((2 * π) • w) 0
  have hξ : ⟪(2 * π) • w, θ⟫ = 0 := by rw [real_inner_comm]; exact hθξ
  have hlim := ((tendsto_bornDatum_ewaldLift i₁ hθ ((2 * π) • w)).sub
    (tendsto_bornDatum_ewaldLift i₂ hθ ((2 * π) • w)))
  have := tendsto_nhds_unique hlim (h θ _ hθ hξ)
  rw [fourier_eq_bornDatum, fourier_eq_bornDatum]
  exact sub_eq_zero.1 this

end Radon

section Reconstruction

/-- `(-w₁, w₀, 0)`, orthogonal to `w`. -/
def perpVec (w : E3) : E3 :=
  (-(w 1)) • EuclideanSpace.single 0 1 + (w 0) • EuclideanSpace.single 1 1

/-- A measurable unit direction field orthogonal to `w`: `perpVec w` normalised, and `e₀` when
`w` lies on the third axis. -/
def perpDir (w : E3) : E3 :=
  if perpVec w = 0 then EuclideanSpace.single 0 1 else ‖perpVec w‖⁻¹ • perpVec w

theorem inner_perpVec (w : E3) : ⟪perpVec w, w⟫ = 0 := by
  simp only [perpVec, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
  simp
  ring

theorem perpVec_one (w : E3) : perpVec w 1 = w 0 := by
  simp [perpVec]

theorem norm_perpDir (w : E3) : ‖perpDir w‖ = 1 := by
  unfold perpDir
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem inner_perpDir (w : E3) : ⟪w, perpDir w⟫ = 0 := by
  rw [real_inner_comm]
  unfold perpDir
  split_ifs with h
  · have h0 : w 0 = 0 := by rw [← perpVec_one, h]; rfl
    simp [EuclideanSpace.inner_single_left, h0]
  · rw [inner_smul_left, inner_perpVec, mul_zero]

theorem continuous_perpVec : Continuous perpVec := by
  unfold perpVec
  fun_prop

theorem measurable_perpDir : Measurable perpDir := by
  unfold perpDir
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_eq_fun continuous_perpVec.measurable measurable_const
  · exact (continuous_perpVec.norm.measurable.inv).smul continuous_perpVec.measurable

/-- Band-limited Fourier inversion `η_B(x) = ∫_{‖w‖ ≤ B} e^{2πi⟪w, x⟫} 𝓕η(w) dw`. -/
def bandRecon (η : E3 → ℂ) (B : ℝ) (x : E3) : ℂ :=
  ∫ w in closedBall (0 : E3) B, 𝐞 ⟪w, x⟫ • 𝓕 η w

/-- **Direct Fourier reconstruction from Born data at one wavenumber `k`**: the frequency `w` is
read off the Born datum at the Ewald lift of `2πw` for incident direction `perpDir w ⊥ w`. For
`2πB ≤ k` every lift used lies on its Ewald sphere (`ewaldLift_mem`), i.e. is a measured
far-field datum. -/
def ewaldRecon (η : E3 → ℂ) (k B : ℝ) (x : E3) : ℂ :=
  ∫ w in closedBall (0 : E3) B, 𝐞 ⟪w, x⟫ • bornDatum η (ewaldLift k (perpDir w) ((2 * π) • w))

theorem ewaldLift_perpDir_mem {k B : ℝ} (hk : 0 ≤ k) (hB : 2 * π * B ≤ k) {w : E3}
    (hw : w ∈ closedBall (0 : E3) B) :
    ewaldLift k (perpDir w) ((2 * π) • w) ∈ ewaldSphere3D k (perpDir w) := by
  refine ewaldLift_mem hk (norm_perpDir w) ?_ ?_
  · rw [inner_smul_left, inner_perpDir, mul_zero]
  · rw [mem_closedBall, dist_zero_right] at hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]

theorem measurable_ewaldLift_perpDir (k : ℝ) :
    Measurable fun w : E3 => ewaldLift k (perpDir w) ((2 * π) • w) := by
  unfold ewaldLift
  have hc : Measurable fun w : E3 => √(k ^ 2 - ‖(2 * π) • w‖ ^ 2) - k :=
    (by fun_prop : Continuous fun w : E3 => √(k ^ 2 - ‖(2 * π) • w‖ ^ 2) - k).measurable
  exact (measurable_const_smul _).add (hc.smul measurable_perpDir)

theorem integrableOn_ewaldRecon {η : E3 → ℂ} (hη : Integrable η) (k B : ℝ) (x : E3) :
    IntegrableOn (fun w : E3 => 𝐞 ⟪w, x⟫ • bornDatum η (ewaldLift k (perpDir w) ((2 * π) • w)))
      (closedBall 0 B) := by
  refine Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne ?_
    (M := ∫ y, ‖η y‖) (Eventually.of_forall fun w => ?_)
  · refine (continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul ?_
    exact ((continuous_bornDatum hη).measurable.comp
      (measurable_ewaldLift_perpDir k)).aestronglyMeasurable
  · rw [Circle.norm_smul]; exact norm_bornDatum_le _ _

theorem continuous_fourier {η : E3 → ℂ} (hη : Integrable η) : Continuous (𝓕 η) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hη

theorem integrable_fourierChar_smul {g : E3 → ℂ} (hg : Integrable g) (hgc : Continuous g)
    (x : E3) : Integrable fun w : E3 => 𝐞 ⟪w, x⟫ • g w := by
  refine hg.norm.mono'
    ((continuous_fourierChar.comp (by fun_prop)).smul hgc).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Circle.norm_smul]

theorem integrableOn_bandRecon {η : E3 → ℂ} (hη : Integrable η) (B : ℝ) (x : E3) :
    IntegrableOn (fun w : E3 => 𝐞 ⟪w, x⟫ • 𝓕 η w) (closedBall 0 B) := by
  refine Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne
    ((continuous_fourierChar.comp (by fun_prop)).smul (continuous_fourier hη)).aestronglyMeasurable
    (M := ∫ y, ‖η y‖) (Eventually.of_forall fun w => ?_)
  rw [Circle.norm_smul, fourier_eq_bornDatum]; exact norm_bornDatum_le _ _

/-- **Reconstruction error at finite `k`**: on the band `‖w‖ ≤ B`,
`‖ewaldRecon - bandRecon‖ ≤ (4π² B² M₁(η) / k) · |B(0, B)|`. -/
theorem norm_ewaldRecon_sub_bandRecon_le {η : E3 → ℂ} (hη : Integrable η)
    (h1 : Integrable fun y => ‖y‖ * ‖η y‖) {k B : ℝ} (hk : 0 < k) (x : E3) :
    ‖ewaldRecon η k B x - bandRecon η B x‖ ≤
      4 * π ^ 2 * B ^ 2 / k * firstMoment η * volume.real (closedBall (0 : E3) B) := by
  rw [ewaldRecon, bandRecon, ← integral_sub (integrableOn_ewaldRecon hη k B x)
    (integrableOn_bandRecon hη B x)]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun w hw => ?_
  rw [← smul_sub, Circle.norm_smul, fourier_eq_bornDatum]
  refine (norm_bornDatum_ewaldLift_sub_le hη h1 hk (norm_perpDir w) _).trans ?_
  rw [mem_closedBall, dist_zero_right] at hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, mul_pow,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  have := firstMoment_nonneg η
  gcongr

/-- Band-limited Fourier inversion converges pointwise to `η` as the band grows. -/
theorem tendsto_bandRecon {η : E3 → ℂ} (hη : Integrable η) (hηc : Continuous η)
    (hF : Integrable (𝓕 η)) (x : E3) :
    Tendsto (fun n : ℕ => bandRecon η n x) atTop (𝓝 (η x)) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume)
    (f := fun w : E3 => 𝐞 ⟪w, x⟫ • 𝓕 η w) (s := fun n : ℕ => closedBall (0 : E3) n)
    (fun _ => measurableSet_closedBall)
    (fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.2 h))
    (integrable_fourierChar_smul hF (continuous_fourier hη) x).integrableOn
  rw [iUnion_closedBall_nat, Measure.restrict_univ] at h
  have hinv : ∫ w, 𝐞 ⟪w, x⟫ • 𝓕 η w = η x := by
    rw [← Real.fourierInv_eq]; exact hη.fourierInv_fourier_eq hF hηc.continuousAt
  rw [hinv] at h
  exact h

/-- **Ewald → Radon reconstruction**: reading the band `‖w‖ ≤ n` from Born data at a single
wavenumber `k_n` (one datum per frequency, on the Ewald sphere once `2πn ≤ k_n`) recovers `η(x)`
in the limit, provided `|B(0, n)| n² / k_n → 0`. -/
theorem tendsto_ewaldRecon {η : E3 → ℂ} (hη : Integrable η) (hηc : Continuous η)
    (hF : Integrable (𝓕 η)) (h1 : Integrable fun y => ‖y‖ * ‖η y‖) {k : ℕ → ℝ}
    (hk : ∀ n, 0 < k n)
    (hrate : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / k n * volume.real (closedBall (0 : E3) n))
      atTop (𝓝 0)) (x : E3) :
    Tendsto (fun n : ℕ => ewaldRecon η (k n) n x) atTop (𝓝 (η x)) := by
  have hd : Tendsto (fun n : ℕ => ewaldRecon η (k n) n x - bandRecon η n x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_ewaldRecon_sub_bandRecon_le hη h1 (hk n) x) ?_
    have := hrate.const_mul (4 * π ^ 2 * firstMoment η)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    ring
  have := (tendsto_bandRecon hη hηc hF x).add hd
  rw [add_zero] at this
  exact this.congr fun n => by ring

theorem volume_real_closedBall (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall (0 : E3) r) = r ^ 3 * volume.real (closedBall (0 : E3) 1) := by
  rw [Measure.real, Measure.real, Measure.addHaar_closedBall' volume 0 hr,
    finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The reconstruction converges as soon as `n⁵ / k_n → 0`. -/
theorem tendsto_ewaldRecon_of_pow {η : E3 → ℂ} (hη : Integrable η) (hηc : Continuous η)
    (hF : Integrable (𝓕 η)) (h1 : Integrable fun y => ‖y‖ * ‖η y‖) {k : ℕ → ℝ}
    (hk : ∀ n, 0 < k n) (hrate : Tendsto (fun n : ℕ => (n : ℝ) ^ 5 / k n) atTop (𝓝 0)) (x : E3) :
    Tendsto (fun n : ℕ => ewaldRecon η (k n) n x) atTop (𝓝 (η x)) := by
  refine tendsto_ewaldRecon hη hηc hF h1 hk ?_ x
  have := hrate.mul_const (volume.real (closedBall (0 : E3) 1))
  rw [zero_mul] at this
  refine this.congr fun n => ?_
  rw [volume_real_closedBall _ (Nat.cast_nonneg n)]
  ring

/-- An admissible wavenumber schedule: `k_n = 8(n+1)⁶` satisfies `2πn ≤ k_n` (every datum used is
on its Ewald sphere) and `n⁵/k_n → 0`. -/
theorem wavenumber_schedule :
    (∀ n : ℕ, 0 < 8 * ((n : ℝ) + 1) ^ 6 ∧ 2 * π * n ≤ 8 * ((n : ℝ) + 1) ^ 6) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ 5 / (8 * ((n : ℝ) + 1) ^ 6)) atTop (𝓝 0) := by
  refine ⟨fun n => ⟨by positivity, ?_⟩, ?_⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith [Real.pi_le_four]
  · refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (n : ℝ) ^ 5 ≤ ((n : ℝ) + 1) ^ 5 := pow_le_pow_left₀ hn (by linarith) 5
    nlinarith [pow_nonneg hn 5]

end Reconstruction

/-- **Ewald → Radon high-frequency limit in `ℝ³`** (honest core). For continuous compactly
supported contrasts `η`, `η'`, wavenumber `k > 0`, unit incident direction `θ` and `ξ ⊥ θ`:
1. for `‖ξ‖ ≤ k` the lift `ζ_E = ξ + (√(k² - ‖ξ‖²) - k)θ` lies on the Ewald sphere and projects to
   `ξ` on `θ⊥`,
2. the Ewald defect satisfies `‖ξ‖²/(2k) ≤ ‖ζ_E - ξ‖ ≤ ‖ξ‖²/k` (the rate is sharp in `k`),
3. the Born datum in wavenumber units is `𝓕η(ζ/(2π))`,
4. the Born datum at `ζ_E` is within `‖ξ‖² M₁(η)/k` of the Fourier slice of the X-ray projection,
5. it converges to that slice as `k → ∞`, and
6. high-frequency Born data determine `η`. -/
theorem ewaldToRadonHighFreqLimit3D {η η' : E3 → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (hη' : Continuous η') (hη'c : HasCompactSupport η') {k : ℝ}
    (hk : 0 < k) {θ ξ : E3} (hθ : ‖θ‖ = 1) (hξ : ⟪ξ, θ⟫ = 0) :
    (‖ξ‖ ≤ k → ewaldLift k θ ξ ∈ ewaldSphere3D k θ ∧
      ewaldLift k θ ξ - ⟪ewaldLift k θ ξ, θ⟫ • θ = ξ ∧
      ‖ξ‖ ^ 2 / (2 * k) ≤ ‖ewaldLift k θ ξ - ξ‖) ∧
    ‖ewaldLift k θ ξ - ξ‖ ≤ ‖ξ‖ ^ 2 / k ∧
    (∀ ζ : E3, bornDatum η ζ = 𝓕 η ((2 * π)⁻¹ • ζ)) ∧
    ‖bornDatum η (ewaldLift k θ ξ) - xraySlice η θ ((2 * π)⁻¹ • ξ)‖ ≤
      ‖ξ‖ ^ 2 / k * firstMoment η ∧
    Tendsto (fun k : ℝ => bornDatum η (ewaldLift k θ ξ)) atTop
      (𝓝 (xraySlice η θ ((2 * π)⁻¹ • ξ))) ∧
    ((∀ θ ξ : E3, ‖θ‖ = 1 → ⟪ξ, θ⟫ = 0 → Tendsto
      (fun k : ℝ => bornDatum η (ewaldLift k θ ξ) - bornDatum η' (ewaldLift k θ ξ)) atTop
        (𝓝 0)) → η = η') :=
  ⟨fun hs => ⟨ewaldLift_mem hk.le hθ hξ hs, ewaldLift_sub_proj hθ hξ k,
      le_norm_ewaldLift_sub hk hθ hs⟩,
    norm_ewaldLift_sub_le hk hθ ξ, bornDatum_eq_fourier η,
    norm_bornDatum_ewaldLift_sub_xraySlice_le hη hηc hk hθ hξ,
    tendsto_bornDatum_ewaldLift_xraySlice hη hηc hθ hξ,
    eq_of_tendsto_bornDatum_ewaldLift_sub hη hηc hη' hη'c⟩

end MathlibExt.Analysis.Scattering.EwaldToRadonHighFreqLimit3D
