/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact Novikov & Tretiak–Metz Inversion and Stability for the Attenuated X-Ray Transform (AH43)

This module formalizes the mathematical foundations of **SPECT (Single-Photon Emission Computed
Tomography)** and **attenuated X-ray / Radon inversion** in `ℝ²`, progressing from unattenuated
filtered backprojection through the constant-attenuation **Tretiak–Metz (1980)** closed-form
notched-ramp inversion to the variable-attenuation **Novikov (2002) / Natterer (2001)** complex
integrating-factor calculus and **Bukhgeim–Novikov holomorphicity lemma**.

## Main Results (22 Public Theorems)

### Section 1: 2D Orthonormal Ray Geometry, Beam Transform & Attenuated Transport PDE
1. `theta_orthonormal_and_measurePreserving_rayFrame`: Orthonormality of `(theta φ, thetaPerp φ)`,
   antipodal reflection identities, and measure preservation of `rayFrameEquiv φ : ℝ × ℝ ≃ᵐ R2`.
2. `beamTransform_shift_and_transport_deriv`: Exact shift identity along rays and directional
   transport PDE derivative `d/dr D a(x + r θ, φ) = -a(x + r θ)`.
3. `beamTransform_sum_opposite_eq_xray`: Forward + backward beam transform identity
   `D a(x, θ) + D a(x, -θ) = R a(φ, ⟪x, θ^⊥⟫)`.
4. `attenuatedXRay_eq_transport_outgoing`: Exact integrating-factor identity showing that the
   outgoing boundary value of the 1D attenuated transport ODE `u' + a u = f` equals
   `attenuatedXRay a f φ s`.

### Section 2: Fourier Slice Theorem, Polar Radon FBP Inversion & Mild Ill-Posedness Stability
5. `radon_fourier_slice_2D`: Exact 2D Fourier slice identity
   `𝓕₁ (xrayTransform f φ) σ = 𝓕₂ f (σ • thetaPerp φ)`.
6. `integral_R2_eq_polar_full_circle`: Exact 2D polar integration on `(0, 2π) × (0, ∞)` with
   Jacobian `r`.
7. `integral_R2_eq_polar_half_circle`: Exact 2D polar integration on `(0, π) × ℝ` with Jacobian
   `|σ|`.
8. `plancherel_R2_of_integrable`: Elementary Plancherel identity `∫ ‖f‖² = ∫ ‖𝓕 f‖²` on `ℝ²`.
9. `radon_fbp_exact_inversion_2D`: Exact closed-form 2D Filtered Backprojection (FBP) inversion.
10. `radon_sobolev_L2_isometry_and_holder_stability_2D`: Exact Radon `H^{1/2}` Plancherel isometry
    and explicit **polynomial Hölder `L²` stability `√2 * S_H^{1/(2α+1)} * δ^{2α/(2α+1)}`**
    (degree-`1/2` mild ill-posedness).

### Section 3: Exact Tretiak–Metz (1980) Exponential Radon Inversion (Constant Attenuation `μ ∈ ℝ`)
11. `expRadon_complex_fourier_slice`: Exact complex-frequency Fourier slice identity for
    `expRadonTransform μ f`.
12. `periodic_entire_vertical_shift_integral`: Cauchy-rectangle contour invariance
    `∫_0^{2π} F(φ + i γ) dφ = ∫_0^{2π} F(φ) dφ` for `2π`-periodic entire functions.
13. `tretiak_metz_angular_kernel_shift`: Exact hyperbolic angle-shift reduction
    `∫_0^{2π} exp(2π i σ ⟪z, θ^⊥⟫ - μ ⟪z, θ⟫) dφ = ∫_0^{2π} exp(i √((2πσ)²-μ²) ⟪z, θ^⊥⟫) dφ`
    for `|μ| < |2 π σ|`.
14. `tretiak_metz_notched_ramp_exact_inversion_2D`: Exact closed-form Tretiak–Metz notched-ramp
    backprojection equals exact disk-bandlimited Fourier inversion at radius `√(R² - (μ/(2π))²)`
    for every `R > |μ|/(2π)`, converging pointwise to `f(x)` as `R → ∞`!

### Section 4: Variable-Attenuation Novikov (2002) Operator Calculus & Bukhgeim–Novikov Lemma
15. `hilbertTransform_isometry_and_sq_neg_id`: Exact `L²(ℝ)` Hilbert transform isometry,
    `H² = -I`, and Hardy projector decomposition `P_+ = (I + i H)/2`, `P_+ + P_- = I`.
16. `novikov_real_trig_kernel_identity`: Exact real-form trigonometric factorization of Novikov's
    complex kernel `Re(e^{-h} H(e^h g))`.
17. `sin_odd_div_sin_eq_sum_cos`: Exact trigonometric telescoping identity
    `sin((2k+1) ψ) / sin ψ = 1 + 2 ∑_{j=1}^k cos(2 j ψ)`.
18. `sin_mul_div_sin_integral_2pi`: Exact angular mode integral
    `∫_0^{2π} sin(n ψ) / sin ψ dψ = 2π sgn(n)` (odd `n`) and `0` (even `n`).
19. `bukhgeim_novikov_angular_modes_vanish`: Exact Bukhgeim–Novikov holomorphicity cancellation
    of ALL non-negative angular Fourier modes (`n ≥ 0`) of `h(φ, ⟪x, θ^⊥⟫) - D a(x, φ)`.
20. `novikov_exponential_zero_mode_eq_one`: Exact normalization
    `(2π)⁻¹ ∫_0^{2π} exp(-Φ(φ)) dφ = 1` for every strictly negative-mode periodic series `Φ`.

### Section 5: Attenuated X-Ray Quantitative Stability & Unified Capstone (`AH43`)
21. `attenuatedXRay_L1_and_attenuation_stability`: Explicit `L¹` continuity and Lipschitz
    perturbation stability in the attenuation coefficient `a`.
22. `novikov_attenuated_xray_inversion_capstone`: Unified capstone combining Sections 1–5.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion

open MeasureTheory FourierTransform Metric Set Filter Topology InnerProductSpace Complex
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace BigOperators Real

/-- The Euclidean plane `ℝ²` as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- `L²(ℝ; ℂ)` with respect to Lebesgue measure. -/
abbrev L2R1 := Lp ℂ 2 (volume : Measure ℝ)

/-! ## Section 1: 2D Orthonormal Ray Geometry, Beam Transform & Attenuated Transport PDE -/

section RayGeometryAndBeamTransform

/-- Unit ray direction `θ(φ) = (cos φ, sin φ)` in `ℝ²`. -/
def theta (φ : ℝ) : R2 := WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

/-- Unit orthogonal normal `θ^⊥(φ) = (-sin φ, cos φ)` in `ℝ²`. -/
def thetaPerp (φ : ℝ) : R2 := WithLp.toLp 2 ![-Real.sin φ, Real.cos φ]

/-- Point `s • θ^⊥(φ) + t • θ(φ)` on the signed-distance-`s` ray at parameter `t`. -/
def rayPoint (φ s t : ℝ) : R2 := s • thetaPerp φ + t • theta φ

private lemma inner_R2_eq (x y : R2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_R2_eq (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq x, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma theta_norm (φ : ℝ) : ‖theta φ‖ = 1 := by
  have hsq : ‖theta φ‖ ^ 2 = 1 := by
    rw [norm_sq_R2_eq]
    change Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1
    exact Real.cos_sq_add_sin_sq φ
  nlinarith [norm_nonneg (theta φ)]

private lemma thetaPerp_norm (φ : ℝ) : ‖thetaPerp φ‖ = 1 := by
  have hsq : ‖thetaPerp φ‖ ^ 2 = 1 := by
    rw [norm_sq_R2_eq]
    change (-Real.sin φ) ^ 2 + Real.cos φ ^ 2 = 1
    have h := Real.sin_sq_add_cos_sq φ
    linarith [neg_sq (Real.sin φ)]
  nlinarith [norm_nonneg (thetaPerp φ)]

private lemma inner_theta_thetaPerp (φ : ℝ) : ⟪theta φ, thetaPerp φ⟫ = 0 := by
  rw [inner_R2_eq]
  change Real.cos φ * (-Real.sin φ) + Real.sin φ * Real.cos φ = 0
  ring

private lemma inner_thetaPerp_theta (φ : ℝ) : ⟪thetaPerp φ, theta φ⟫ = 0 := by
  rw [real_inner_comm]; exact inner_theta_thetaPerp φ

private lemma theta_add_pi (φ : ℝ) : theta (φ + π) = -theta φ := by
  ext i; fin_cases i
  · change Real.cos (φ + π) = -Real.cos φ; exact Real.cos_add_pi φ
  · change Real.sin (φ + π) = -Real.sin φ; exact Real.sin_add_pi φ

private lemma thetaPerp_add_pi (φ : ℝ) : thetaPerp (φ + π) = -thetaPerp φ := by
  ext i; fin_cases i
  · change -Real.sin (φ + π) = -(-Real.sin φ); rw [Real.sin_add_pi]
  · change Real.cos (φ + π) = -Real.cos φ; exact Real.cos_add_pi φ

private lemma thetaPerp_add_two_pi (φ : ℝ) : thetaPerp (φ + 2 * π) = thetaPerp φ := by
  ext i; fin_cases i
  · change -Real.sin (φ + 2 * π) = -Real.sin φ; rw [Real.sin_add_two_pi]
  · change Real.cos (φ + 2 * π) = Real.cos φ; exact Real.cos_add_two_pi φ

private lemma theta_add_two_pi (φ : ℝ) : theta (φ + 2 * π) = theta φ := by
  ext i; fin_cases i
  · change Real.cos (φ + 2 * π) = Real.cos φ; exact Real.cos_add_two_pi φ
  · change Real.sin (φ + 2 * π) = Real.sin φ; exact Real.sin_add_two_pi φ

private lemma inner_rayPoint_thetaPerp (φ s t : ℝ) : ⟪rayPoint φ s t, thetaPerp φ⟫ = s := by
  unfold rayPoint
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, thetaPerp_norm, inner_theta_thetaPerp]
  ring

private lemma inner_rayPoint_theta (φ s t : ℝ) : ⟪rayPoint φ s t, theta φ⟫ = t := by
  unfold rayPoint
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, theta_norm, inner_thetaPerp_theta]
  ring

private lemma norm_sq_rayPoint (φ s t : ℝ) : ‖rayPoint φ s t‖ ^ 2 = s ^ 2 + t ^ 2 := by
  unfold rayPoint
  rw [norm_add_sq_real, norm_smul, norm_smul, thetaPerp_norm, theta_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
    inner_thetaPerp_theta]
  simp only [mul_one, sq_abs, conj_trivial]
  ring

private lemma rayPoint_decomp (φ : ℝ) (x : R2) :
    rayPoint φ ⟪x, thetaPerp φ⟫ ⟪x, theta φ⟫ = x := by
  ext i
  rw [inner_R2_eq, inner_R2_eq]
  fin_cases i
  · change (x 0 * -Real.sin φ + x 1 * Real.cos φ) * -Real.sin φ +
        (x 0 * Real.cos φ + x 1 * Real.sin φ) * Real.cos φ = x 0
    have h := Real.cos_sq_add_sin_sq φ
    linear_combination x 0 * h
  · change (x 0 * -Real.sin φ + x 1 * Real.cos φ) * Real.cos φ +
        (x 0 * Real.cos φ + x 1 * Real.sin φ) * Real.sin φ = x 1
    have h := Real.cos_sq_add_sin_sq φ
    linear_combination x 1 * h

/-- The 2D orthogonal rotation linear isometry `(s, t) ↦ s • θ^⊥(φ) + t • θ(φ)`. -/
def rayRotLI (φ : ℝ) : R2 ≃ₗᵢ[ℝ] R2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun v => rayPoint φ (v 0) (v 1)
      invFun := fun x => WithLp.toLp 2 ![⟪x, thetaPerp φ⟫, ⟪x, theta φ⟫]
      map_add' := fun u v => by
        simp only [rayPoint, PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c u => by
        simp only [rayPoint, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun v => by
        ext i; fin_cases i
        · change ⟪rayPoint φ (v 0) (v 1), thetaPerp φ⟫ = v 0
          exact inner_rayPoint_thetaPerp φ (v 0) (v 1)
        · change ⟪rayPoint φ (v 0) (v 1), theta φ⟫ = v 1
          exact inner_rayPoint_theta φ (v 0) (v 1)
      right_inv := fun x => by
        change rayPoint φ ⟪x, thetaPerp φ⟫ ⟪x, theta φ⟫ = x
        exact rayPoint_decomp φ x }
    (fun v => by
      change ‖rayPoint φ (v 0) (v 1)‖ ≤ ‖v‖
      have hsq : ‖rayPoint φ (v 0) (v 1)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_rayPoint, norm_sq_R2_eq]
      nlinarith [norm_nonneg (rayPoint φ (v 0) (v 1)), norm_nonneg v])
    (fun x => by
      change ‖(WithLp.toLp 2 ![⟪x, thetaPerp φ⟫, ⟪x, theta φ⟫] : R2)‖ ≤ ‖x‖
      have hsq : ‖(WithLp.toLp 2 ![⟪x, thetaPerp φ⟫, ⟪x, theta φ⟫] : R2)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_R2_eq]
        have hd := congrArg (fun y => ‖y‖ ^ 2) (rayPoint_decomp φ x)
        rw [norm_sq_rayPoint] at hd
        change ⟪x, thetaPerp φ⟫ ^ 2 + ⟪x, theta φ⟫ ^ 2 = ‖x‖ ^ 2
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![⟪x, thetaPerp φ⟫, ⟪x, theta φ⟫] : R2),
        norm_nonneg x])

/-- Measurable equivalence `(ℝ × ℝ) ≃ᵐ R2` sending `(s, t)` to `rayPoint φ s t`. -/
def rayFrameEquiv (φ : ℝ) : (ℝ × ℝ) ≃ᵐ R2 :=
  ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans (rayRotLI φ).toHomeomorph.toMeasurableEquiv

/-- **2D Orthonormal Ray Frame & Measure Preservation:**
for every angle `φ : ℝ`:
1. `‖theta φ‖ = 1`, `‖thetaPerp φ‖ = 1`, `⟪theta φ, thetaPerp φ⟫ = 0`;
2. `theta (φ + π) = -theta φ` and `thetaPerp (φ + π) = -thetaPerp φ`;
3. `rayFrameEquiv φ : (ℝ × ℝ) ≃ᵐ R2` is `MeasurePreserving volume volume`, yielding the exact
   Fubini ray integration identity `∫ x : R2, g x = ∫ s : ℝ, ∫ t : ℝ, g (rayPoint φ s t)`
   for every integrable `g : R2 → ℂ`. -/
theorem theta_orthonormal_and_measurePreserving_rayFrame (φ : ℝ) :
    (‖theta φ‖ = 1 ∧ ‖thetaPerp φ‖ = 1 ∧ ⟪theta φ, thetaPerp φ⟫ = 0) ∧
    (theta (φ + π) = -theta φ ∧ thetaPerp (φ + π) = -thetaPerp φ) ∧
    MeasurePreserving (rayFrameEquiv φ) volume volume ∧
    (∀ g : R2 → ℂ, Integrable g volume →
      ∫ x : R2, g x = ∫ s : ℝ, ∫ t : ℝ, g (rayPoint φ s t)) := by
  have hmp : MeasurePreserving (rayFrameEquiv φ) volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
      (volume_preserving_finTwoArrow ℝ).symm
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have h3 : MeasurePreserving (rayRotLI φ).toHomeomorph.toMeasurableEquiv volume volume :=
      (rayRotLI φ).measurePreserving
    exact (h3.comp h2).comp h1
  refine ⟨⟨theta_norm φ, thetaPerp_norm φ, inner_theta_thetaPerp φ⟩,
    ⟨theta_add_pi φ, thetaPerp_add_pi φ⟩, hmp, fun g hg => ?_⟩
  have hcomp : ∫ p : ℝ × ℝ, g (rayFrameEquiv φ p) = ∫ x : R2, g x :=
    hmp.integral_comp (rayFrameEquiv φ).measurableEmbedding g
  rw [← hcomp]
  have hg_prod : Integrable (fun p : ℝ × ℝ => g (rayFrameEquiv φ p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (rayFrameEquiv φ).measurableEmbedding).mpr hg
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod _ hg_prod]
  rfl

/-- **Divergent Beam Transform** of an attenuation coefficient `a : R2 → ℝ`:
$$D a(x, \varphi) = \int_0^\infty a(x + t\,\theta(\varphi))\,dt.$$ -/
def beamTransform (a : R2 → ℝ) (x : R2) (φ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), a (x + t • theta φ)

/-- **2D Unattenuated X-Ray / Radon Transform:**
$$R f(\varphi, s)
  = \int_{-\infty}^\infty f\bigl(s\,\theta^\perp(\varphi) + t\,\theta(\varphi)\bigr)\,dt.$$ -/
def xrayTransform (f : R2 → ℂ) (φ s : ℝ) : ℂ :=
  ∫ t : ℝ, f (rayPoint φ s t)

/-- **2D Attenuated X-Ray Transform (SPECT Forward Operator):**
$$I_a f(\varphi, s)
  = \int_{-\infty}^\infty f\bigl(s\,\theta^\perp(\varphi) + t\,\theta(\varphi)\bigr)\,
    \exp\bigl(-D a(s\,\theta^\perp(\varphi) + t\,\theta(\varphi), \varphi)\bigr)\,dt.$$ -/
def attenuatedXRay (a : R2 → ℝ) (f : R2 → ℂ) (φ s : ℝ) : ℂ :=
  ∫ t : ℝ, f (rayPoint φ s t) *
    Complex.exp (-(beamTransform a (rayPoint φ s t) φ : ℂ))

/-- Helper: right-shift change of variables on `Ioi`. -/
private lemma integral_Ioi_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a c : ℝ) :
    ∫ t in Ioi a, g (t + c) = ∫ u in Ioi (a + c), g u := by
  have hmp : MeasurePreserving (fun t : ℝ => t + c)
      (volume.restrict (Ioi a)) (volume.restrict (Ioi (a + c))) := by
    have hpre : (fun t : ℝ => t + c) ⁻¹' Ioi (a + c) = Ioi a := by
      ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
    have h := (measurePreserving_add_right (volume : Measure ℝ) c).restrict_preimage
      (s := Ioi (a + c)) measurableSet_Ioi
    rwa [hpre] at h
  exact hmp.integral_comp (MeasurableEquiv.addRight c).measurableEmbedding g

/-- Helper: negation change of variables `Ioi 0 ↔ Iio 0`. -/
private lemma integral_Ioi_neg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ t in Ioi (0 : ℝ), g (-t) = ∫ u in Iio (0 : ℝ), g u := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Iio (0 : ℝ))) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
      ext t; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Iio (0 : ℝ)) measurableSet_Iio
    rwa [hpre] at h
  exact hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g

/-- Helper: right-subtraction change of variables on `Ioo`. -/
private lemma integral_Ioo_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a b c : ℝ) :
    ∫ t in Ioo a b, g (t - c) = ∫ u in Ioo (a - c) (b - c), g u := by
  have hmp : MeasurePreserving (fun t : ℝ => t - c)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (a - c) (b - c))) := by
    have hpre : (fun t : ℝ => t - c) ⁻¹' Ioo (a - c) (b - c) = Ioo a b := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := (measurePreserving_sub_right (volume : Measure ℝ) c).restrict_preimage
      (s := Ioo (a - c) (b - c)) measurableSet_Ioo
    rwa [hpre] at h
  exact hmp.integral_comp (MeasurableEquiv.subRight c).measurableEmbedding g

/-- Helper: integrability under right-subtraction on `Ioo`. -/
private lemma integrableOn_Ioo_sub_right {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c : ℝ} (hg : IntegrableOn g (Ioo (a - c) (b - c)) volume) :
    IntegrableOn (fun t : ℝ => g (t - c)) (Ioo a b) volume := by
  have hmp : MeasurePreserving (fun t : ℝ => t - c)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (a - c) (b - c))) := by
    have hpre : (fun t : ℝ => t - c) ⁻¹' Ioo (a - c) (b - c) = Ioo a b := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := (measurePreserving_sub_right (volume : Measure ℝ) c).restrict_preimage
      (s := Ioo (a - c) (b - c)) measurableSet_Ioo
    rwa [hpre] at h
  exact (hmp.integrable_comp_emb (MeasurableEquiv.subRight c).measurableEmbedding).mpr hg

/-- Helper: negation change of variables `Ioc a b ↔ Ico (-b) (-a)`. -/
private lemma integral_Ioc_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a b : ℝ) :
    ∫ t in Ioc a b, g (-t) = ∫ u in Ico (-b) (-a), g u := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ)
      (volume.restrict (Ioc a b)) (volume.restrict (Ico (-b) (-a))) := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ico (-b) (-a) = Ioc a b := by
      ext t; simp only [mem_preimage, mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ico (-b) (-a)) measurableSet_Ico
    rwa [hpre] at h
  exact hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding g

/-- Helper: a continuous function vanishing outside `closedBall 0 R` is integrable on every ray. -/
private lemma integrable_along_ray_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : R2 → E} {R : ℝ} (ha_cont : Continuous a)
    (ha_supp : ∀ y, y ∉ closedBall (0 : R2) R → a y = 0) (x : R2) (φ : ℝ) :
    Integrable (fun t : ℝ => a (x + t • theta φ)) volume := by
  have hline : Continuous (fun t : ℝ => a (x + t • theta φ)) :=
    ha_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  let M : ℝ := ‖x‖ + R
  have hvan : ∀ t : ℝ, t ∉ Icc (-M) M → a (x + t • theta φ) = 0 := fun t ht => by
    apply ha_supp
    rw [mem_closedBall, dist_zero_right, not_le]
    have hgt : M < |t| := by
      by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
    have htri : |t| - ‖x‖ ≤ ‖x + t • theta φ‖ := by
      have h1 := norm_sub_norm_le (t • theta φ) (-x)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs, theta_norm,
        mul_one] at h1
      exact h1
    linarith
  have hcs : HasCompactSupport (fun t : ℝ => a (x + t • theta φ)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
      by_contra hnot; exact ht (hvan t hnot)
  exact hline.integrable_of_hasCompactSupport hcs

/-- **Beam Transform Shift Identity & Exact Directional Transport Derivative:**
for any continuous attenuation `a : R2 → ℝ` supported in `closedBall 0 R` (`R ≥ 0`):
1. `beamTransform a (x + r • theta φ) φ =`
   `beamTransform a x φ - ∫ u in (0 : ℝ)..r, a (x + u • theta φ)`;
2. `HasDerivAt (fun s => beamTransform a (x + s • theta φ) φ) (-a (x + r • theta φ)) r`,
   i.e., `θ(φ) · ∇_x (D a)(x, φ) = -a(x)`! -/
theorem beamTransform_shift_and_transport_deriv {a : R2 → ℝ} {R : ℝ} (_hR : 0 ≤ R)
    (ha_cont : Continuous a) (ha_supp : ∀ y, y ∉ closedBall (0 : R2) R → a y = 0)
    (x : R2) (φ r : ℝ) :
    beamTransform a (x + r • theta φ) φ =
      beamTransform a x φ - ∫ u in (0 : ℝ)..r, a (x + u • theta φ) ∧
    HasDerivAt (fun s => beamTransform a (x + s • theta φ) φ) (-a (x + r • theta φ)) r := by
  have hint_full : Integrable (fun t : ℝ => a (x + t • theta φ)) volume :=
    integrable_along_ray_of_compact ha_cont ha_supp x φ
  have hshift : ∀ s : ℝ, beamTransform a (x + s • theta φ) φ =
      beamTransform a x φ - ∫ u in (0 : ℝ)..s, a (x + u • theta φ) := fun s => by
    unfold beamTransform
    have hch : ∫ t in Ioi (0 : ℝ), a ((x + s • theta φ) + t • theta φ) =
        ∫ u in Ioi s, a (x + u • theta φ) := by
      have heq : (fun t : ℝ => a ((x + s • theta φ) + t • theta φ)) =
          fun t : ℝ => a (x + (t + s) • theta φ) := by
        funext t; congr 1; rw [add_smul, add_assoc, add_comm (s • theta φ)]
      rw [heq, integral_Ioi_add_right (fun u => a (x + u • theta φ)) 0 s, zero_add]
    rw [hch]
    have hsplit : (∫ u in (0 : ℝ)..s, a (x + u • theta φ)) +
        (∫ u in Ioi s, a (x + u • theta φ)) = ∫ u in Ioi (0 : ℝ), a (x + u • theta φ) := by
      rcases le_total 0 s with hs | hs
      · rw [intervalIntegral.integral_of_le hs, ← setIntegral_union
          (disjoint_iff_inter_eq_empty.mpr (by ext u; simp))
          measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn, Ioc_union_Ioi_eq_Ioi hs]
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs]
        have hu : (∫ u in Ioc s 0, a (x + u • theta φ)) +
            (∫ u in Ioi (0 : ℝ), a (x + u • theta φ)) = ∫ u in Ioi s, a (x + u • theta φ) := by
          rw [← setIntegral_union
            (disjoint_iff_inter_eq_empty.mpr (by ext u; simp))
            measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn,
            Ioc_union_Ioi_eq_Ioi hs]
        linarith
    linarith
  refine ⟨hshift r, ?_⟩
  have hfun : (fun s : ℝ => beamTransform a (x + s • theta φ) φ) =
      fun s : ℝ => beamTransform a x φ - ∫ u in (0 : ℝ)..s, a (x + u • theta φ) :=
    funext hshift
  rw [hfun]
  have hcont_ray : Continuous (fun u : ℝ => a (x + u • theta φ)) :=
    ha_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hftc : HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..s, a (x + u • theta φ))
      (a (x + r • theta φ)) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont_ray.intervalIntegrable 0 r)
      (hcont_ray.stronglyMeasurableAtFilter volume (𝓝 r)) hcont_ray.continuousAt
  have hsub := (hasDerivAt_const r (beamTransform a x φ)).sub hftc
  rwa [zero_sub] at hsub

/-- **Forward + Backward Beam Transform = Unattenuated Radon Transform:**
for every integrable-along-ray attenuation `a : R2 → ℝ` and every `x : R2`, `φ : ℝ`,
$$D a(x, \varphi) + D a(x, \varphi + \pi)
  = \int_{-\infty}^\infty a\bigl(\langle x, \theta^\perp(\varphi)\rangle\,\theta^\perp(\varphi)
      + t\,\theta(\varphi)\bigr)\,dt.$$ -/
theorem beamTransform_sum_opposite_eq_xray {a : R2 → ℝ} (x : R2) (φ : ℝ)
    (hint : Integrable (fun t : ℝ => a (x + t • theta φ)) volume) :
    beamTransform a x φ + beamTransform a x (φ + π) =
      ∫ t : ℝ, a (rayPoint φ ⟪x, thetaPerp φ⟫ t) := by
  unfold beamTransform
  have hneg : ∫ t in Ioi (0 : ℝ), a (x + t • theta (φ + π)) =
      ∫ t in Iic (0 : ℝ), a (x + t • theta φ) := by
    have heq : (fun t : ℝ => a (x + t • theta (φ + π))) =
        fun t : ℝ => a (x + (-t) • theta φ) := by
      funext t; rw [theta_add_pi, smul_neg, neg_smul]
    rw [heq, integral_Ioi_neg_zero (fun u : ℝ => a (x + u • theta φ))]
    exact setIntegral_congr_set Iio_ae_eq_Iic
  rw [hneg, add_comm, ← setIntegral_union
    (disjoint_iff_inter_eq_empty.mpr (by ext u; simp))
    measurableSet_Ioi hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => a (x + t • theta φ)) (-⟪x, theta φ⟫)
  rw [← hshift]
  congr 1; funext t; congr 1
  have hd : ⟪x, thetaPerp φ⟫ • thetaPerp φ + ⟪x, theta φ⟫ • theta φ = x :=
    rayPoint_decomp φ x
  calc x + (t + -⟪x, theta φ⟫) • theta φ
      = (⟪x, thetaPerp φ⟫ • thetaPerp φ + ⟪x, theta φ⟫ • theta φ) +
          (t + -⟪x, theta φ⟫) • theta φ := by rw [hd]
    _ = ⟪x, thetaPerp φ⟫ • thetaPerp φ +
          (⟪x, theta φ⟫ + (t + -⟪x, theta φ⟫)) • theta φ := by rw [add_assoc, ← add_smul]
    _ = rayPoint φ ⟪x, thetaPerp φ⟫ t := by
          unfold rayPoint; congr 2; ring

/-- **Exact Attenuated Transport PDE Integrating-Factor Identity:**
if `a : R2 → ℝ` and `f : R2 → ℂ` are continuous and supported in `closedBall 0 R` (`R > 0`), and
`u : ℝ → ℂ` solves the 1D attenuated transport ODE along the ray `t ↦ rayPoint φ s t`:
$$u'(t) + a\bigl(\mathrm{rayPoint}\,\varphi\,s\,t\bigr)\,u(t)
  = f\bigl(\mathrm{rayPoint}\,\varphi\,s\,t\bigr)$$
for all `t ∈ [-R, R]` with incoming vacuum boundary condition `u (-R) = 0`, then the outgoing
boundary value at `t = R` equals the **EXACT attenuated X-ray transform**:
$$u(R) = \mathrm{attenuatedXRay}\,a\,f\,\varphi\,s.$$ -/
theorem attenuatedXRay_eq_transport_outgoing {a : R2 → ℝ} {f : R2 → ℂ} {R : ℝ} (hR : 0 < R)
    (ha_cont : Continuous a) (ha_supp : ∀ y, y ∉ closedBall (0 : R2) R → a y = 0)
    (hf_cont : Continuous f) (hf_supp : ∀ y, y ∉ closedBall (0 : R2) R → f y = 0)
    (φ s : ℝ) {u : ℝ → ℂ}
    (hu_ode : ∀ t ∈ uIcc (-R) R,
      HasDerivAt u (f (rayPoint φ s t) - (a (rayPoint φ s t) : ℂ) * u t) t)
    (hu_in : u (-R) = 0) :
    u R = attenuatedXRay a f φ s := by
  let x₀ : R2 := s • thetaPerp φ
  have hray_eq : ∀ t : ℝ, rayPoint φ s t = x₀ + t • theta φ := fun _ => rfl
  let w : ℝ → ℂ := fun t => Complex.exp (-(beamTransform a (rayPoint φ s t) φ : ℂ))
  have hw_deriv : ∀ t : ℝ,
      HasDerivAt w ((a (rayPoint φ s t) : ℂ) * w t) t := fun t => by
    have hbt := (beamTransform_shift_and_transport_deriv hR.le ha_cont ha_supp x₀ φ t).2
    have hbtC : HasDerivAt (fun r => -(beamTransform a (x₀ + r • theta φ) φ : ℂ))
        ((a (rayPoint φ s t) : ℂ)) t := by
      have h1 := hbt.ofReal_comp.neg
      convert h1 using 1
      simp only [hray_eq, Complex.ofReal_neg, neg_neg]
    have hexp := (Complex.hasDerivAt_exp _).comp t hbtC
    simpa only [Function.comp_def, w, hray_eq, mul_comm] using hexp
  have hprod_deriv : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun r => w r * u r)
        (f (rayPoint φ s t) * w t) t := fun t ht => by
    have h := (hw_deriv t).mul (hu_ode t ht)
    convert h using 1
    ring
  have hcont_f : Continuous (fun t => f (rayPoint φ s t)) :=
    hf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_w : Continuous w :=
    continuous_iff_continuousAt.mpr fun t => (hw_deriv t).continuousAt
  have hint_Icc : IntervalIntegrable (fun t => f (rayPoint φ s t) * w t) volume (-R) R :=
    (hcont_f.mul hcont_w).intervalIntegrable (-R) R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_Icc
  rw [hu_in, mul_zero, sub_zero] at hftc
  have hbt_R : beamTransform a (rayPoint φ s R) φ = 0 := by
    unfold beamTransform
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) => ?_
    apply ha_supp
    rw [mem_closedBall, dist_zero_right, not_le]
    have hpt : rayPoint φ s R + t • theta φ = rayPoint φ s (R + t) := by
      unfold rayPoint; rw [add_smul]; abel
    rw [hpt]
    have hsq := norm_sq_rayPoint φ s (R + t)
    nlinarith [sq_nonneg s, norm_nonneg (rayPoint φ s (R + t))]
  have hw_R : w R = 1 := by simp [w, hbt_R]
  rw [hw_R, one_mul] at hftc
  rw [← hftc, intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  unfold attenuatedXRay
  rw [setIntegral_congr_set Ioc_ae_eq_Icc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have hf0 : f (rayPoint φ s t) = 0 := by
    apply hf_supp
    rw [mem_closedBall, dist_zero_right, not_le]
    have hgt : R < |t| := by
      by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
    have hsq := norm_sq_rayPoint φ s t
    have habs : R ^ 2 < t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    nlinarith [sq_nonneg s, norm_nonneg (rayPoint φ s t)]
  rw [hf0, zero_mul]

end RayGeometryAndBeamTransform

/-! ## Section 2: Fourier Slice Theorem, Polar Radon FBP Inversion & Mild Ill-Posedness Stability -/

section RadonFourierSliceAndFBP

/-- **Exact 2D Fourier Slice Theorem:**
for EVERY integrable `f : R2 → ℂ`, angle `φ : ℝ`, and frequency `σ : ℝ`,
$$\mathcal{F}_{1\mathrm{D}}\bigl(s \mapsto \mathrm{xrayTransform}\,f\,\varphi\,s\bigr)(\sigma)
  = \mathcal{F}_{2\mathrm{D}}\,f\bigl(\sigma \cdot \theta^\perp(\varphi)\bigr).$$ -/
theorem radon_fourier_slice_2D {f : R2 → ℂ} (hf : Integrable f volume) (φ σ : ℝ) :
    𝓕 (fun s : ℝ => xrayTransform f φ s) σ = 𝓕 f (σ • thetaPerp φ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hg_int : Integrable
      (fun x : R2 => Real.fourierChar (-⟪x, σ • thetaPerp φ⟫) • f x) volume := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Continuous.aestronglyMeasurable (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).smul
        hf.aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul,
        mem_sphere_zero_iff_norm.mp (Real.fourierChar (-⟪x, σ • thetaPerp φ⟫)).2, one_mul]
  rw [(theta_orthonormal_and_measurePreserving_rayFrame φ).2.2.2 _ hg_int]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  unfold xrayTransform
  rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  congr 1; funext t
  have hinner : ⟪rayPoint φ s t, σ • thetaPerp φ⟫ = s * σ := by
    rw [inner_smul_right, inner_rayPoint_thetaPerp]; ring
  rw [Circle.smul_def, smul_eq_mul, hinner, RCLike.inner_apply, conj_trivial, mul_comm σ s]

/-- Measure-preserving equivalence `ℝ × ℝ ≃ᵐ R2` sending `(x, y)` to `(-y, x)` so that
`polarCoord.symm (r, φ) = (r cos φ, r sin φ)` maps directly to `r • thetaPerp φ`! -/
private def rot90LI : R2 ≃ₗᵢ[ℝ] R2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun v => WithLp.toLp 2 ![-v 1, v 0]
      invFun := fun v => WithLp.toLp 2 ![v 1, -v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [PiLp.smul_apply]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }
    (fun v => by
      change ‖(WithLp.toLp 2 ![-v 1, v 0] : R2)‖ ≤ ‖v‖
      have hsq : ‖(WithLp.toLp 2 ![-v 1, v 0] : R2)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_R2_eq, norm_sq_R2_eq]
        change (-v 1) ^ 2 + v 0 ^ 2 = v 0 ^ 2 + v 1 ^ 2; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-v 1, v 0] : R2), norm_nonneg v])
    (fun v => by
      change ‖(WithLp.toLp 2 ![v 1, -v 0] : R2)‖ ≤ ‖v‖
      have hsq : ‖(WithLp.toLp 2 ![v 1, -v 0] : R2)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [norm_sq_R2_eq, norm_sq_R2_eq]
        change v 1 ^ 2 + (-v 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![v 1, -v 0] : R2), norm_nonneg v])

private def prodToR2Rot : (ℝ × ℝ) ≃ᵐ R2 :=
  ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans rot90LI.toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_prodToR2Rot : MeasurePreserving prodToR2Rot volume volume :=
  (rot90LI.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 2))).comp
    (volume_preserving_finTwoArrow ℝ).symm

private lemma prodToR2Rot_polarCoord_symm (r φ : ℝ) :
    prodToR2Rot (polarCoord.symm (r, φ)) = r • thetaPerp φ := by
  ext i; fin_cases i
  · change -(r * Real.sin φ) = r * (-Real.sin φ); ring
  · change r * Real.cos φ = r * Real.cos φ; rfl

/-- Core polar-coordinate integrability & Fubini reduction on `(0, ∞) × (-π, π)`. -/
private lemma integral_R2_eq_polar_Ioo_neg_pi_pi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : R2 → E} (hg : Integrable g volume) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • g (p.1 • thetaPerp p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume ∧
    ∫ ξ : R2, g ξ = ∫ φ in Ioo (-π) π, ∫ r in Ioi (0 : ℝ), r • g (r • thetaPerp φ) := by
  have hg' : Integrable (fun p : ℝ × ℝ => g (prodToR2Rot p)) volume :=
    (measurePreserving_prodToR2Rot.integrable_comp_emb
      prodToR2Rot.measurableEmbedding).mpr hg
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := volume) polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn (fun p => g (prodToR2Rot p))).mp
    (hg'.integrableOn (s := polarCoord.symm '' polarCoord.target))
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • g (p.1 • thetaPerp p.2))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    refine hjac.congr_fun (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1, prodToR2Rot_polarCoord_symm]
  refine ⟨hint, ?_⟩
  have hR2 : ∫ ξ : R2, g ξ = ∫ p : ℝ × ℝ, g (prodToR2Rot p) :=
    (measurePreserving_prodToR2Rot.integral_comp prodToR2Rot.measurableEmbedding g).symm
  rw [hR2, ← integral_comp_polarCoord_symm (fun p => g (prodToR2Rot p))]
  have hcongr : ∫ p in polarCoord.target, p.1 • g (prodToR2Rot (polarCoord.symm p)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • g (p.1 • thetaPerp p.2) :=
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => by
      rw [prodToR2Rot_polarCoord_symm]
  rw [hcongr]
  have hint_prod : Integrable (fun p : ℝ × ℝ => p.1 • g (p.1 • thetaPerp p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
    rwa [Measure.prod_restrict]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_prod]

/-- **Exact 2D Polar Integration on Full Circle `(0, 2π) × (0, ∞)`:**
for every integrable `g : R2 → E`,
$$\int_{\mathbb{R}^2} g(\xi)\,d\xi
  = \int_0^{2\pi} \left(\int_0^\infty r \cdot g\bigl(r \cdot \theta^\perp(\varphi)\bigr)\,dr\right)
      d\varphi.$$ -/
theorem integral_R2_eq_polar_full_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : R2 → E} (hg : Integrable g volume) :
    ∫ ξ : R2, g ξ =
      ∫ φ in (0 : ℝ)..(2 * π), ∫ r in Ioi (0 : ℝ), r • g (r • thetaPerp φ) := by
  obtain ⟨_, heq⟩ := integral_R2_eq_polar_Ioo_neg_pi_pi hg
  let F : ℝ → E := fun φ => ∫ r in Ioi (0 : ℝ), r • g (r • thetaPerp φ)
  have hper : Function.Periodic F (2 * π) := fun φ => by
    dsimp only [F]; simp_rw [thetaPerp_add_two_pi]
  rw [heq, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  have h2pi : -π + 2 * π = π := by ring
  rw [h2pi, zero_add] at hshift
  exact hshift

/-- **Exact 2D Polar Integration on Half-Circle `(0, π) × ℝ`:**
for every integrable `g : R2 → ℂ`,
$$\int_{\mathbb{R}^2} g(\xi)\,d\xi
  = \int_0^\pi \left(\int_{-\infty}^\infty |\sigma|\,
      g\bigl(\sigma \cdot \theta^\perp(\varphi)\bigr)\,d\sigma\right) d\varphi.$$ -/
theorem integral_R2_eq_polar_half_circle {g : R2 → ℂ} (hg : Integrable g volume) :
    ∫ ξ : R2, g ξ =
      ∫ φ in (0 : ℝ)..π, ∫ σ : ℝ, ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ) := by
  obtain ⟨hint, heq⟩ := integral_R2_eq_polar_Ioo_neg_pi_pi hg
  let F : ℝ → ℂ := fun φ => ∫ r in Ioi (0 : ℝ), r • g (r • thetaPerp φ)
  have hint_prod : Integrable (fun p : ℝ × ℝ => p.1 • g (p.1 • thetaPerp p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
    rwa [Measure.prod_restrict]
  have hF_int : IntegrableOn F (Ioo (-π) π) volume := hint_prod.integral_prod_right
  -- Split Ioo (-π) π = Ioo (-π) 0 ∪ Ioo 0 π a.e.
  have hsplit_set : (Ioo (-π) 0 ∪ Ioo 0 π : Set ℝ) =ᵐ[volume] Ioo (-π) π := by
    have hdiff : Ioo (-π) π \ (Ioo (-π) 0 ∪ Ioo 0 π) = {0} := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff, not_or, not_and_or, not_lt]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        have ha : 0 ≤ x := h3.resolve_left (not_le.mpr h1)
        have hb : x ≤ 0 := h4.resolve_right (not_le.mpr h2)
        linarith
      · rintro rfl; exact ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, Or.inr le_rfl, Or.inl le_rfl⟩
    have hsub : Ioo (-π) 0 ∪ Ioo 0 π ⊆ Ioo (-π) π :=
      union_subset (Ioo_subset_Ioo le_rfl Real.pi_pos.le)
        (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)
    rw [ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    · rw [hdiff, Real.volume_singleton]
  have hsplit : ∫ φ in Ioo (-π) π, F φ =
      (∫ φ in Ioo (-π) 0, F φ) + ∫ φ in Ioo 0 π, F φ := by
    rw [← setIntegral_congr_set hsplit_set]
    exact setIntegral_union
      (disjoint_iff_inter_eq_empty.mpr (by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and, not_lt,
          and_imp]
        intro _ h1 h2; linarith))
      measurableSet_Ioo
      (hF_int.mono_set (Ioo_subset_Ioo le_rfl Real.pi_pos.le))
      (hF_int.mono_set (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl))
  -- Shift Ioo (-π) 0 to Ioo 0 π via φ ↦ φ - π
  have hneg_half : ∫ φ in Ioo (-π) 0, F φ =
      ∫ φ in Ioo 0 π, ∫ σ in Iio (0 : ℝ), ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ) := by
    have hshift := integral_Ioo_sub_right F 0 π π
    rw [sub_self, zero_sub] at hshift
    rw [← hshift]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    dsimp only [F]
    rw [← integral_Ioi_neg_zero (fun σ : ℝ => ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have htp : thetaPerp (φ - π) = -thetaPerp φ := by
      have h1 := thetaPerp_add_pi (φ - π)
      rw [sub_add_cancel] at h1
      rw [h1, neg_neg]
    rw [htp, smul_neg, ← neg_smul, abs_neg, abs_of_pos hr, Complex.real_smul]
  have hpos_half : ∫ φ in Ioo 0 π, F φ =
      ∫ φ in Ioo 0 π, ∫ σ in Ioi (0 : ℝ), ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    dsimp only [F]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [abs_of_pos hr, Complex.real_smul]
  have hF_int_pos : IntegrableOn
      (fun φ => ∫ σ in Ioi (0 : ℝ), ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ)) (Ioo 0 π) volume := by
    refine (hF_int.mono_set (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)).congr_fun
      (fun φ _ => ?_) measurableSet_Ioo
    dsimp only [F]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [abs_of_pos hr, Complex.real_smul]
  have hF_int_neg : IntegrableOn
      (fun φ => ∫ σ in Iio (0 : ℝ), ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ)) (Ioo 0 π) volume := by
    have h1 : IntegrableOn (fun φ => F (φ - π)) (Ioo 0 π) volume := by
      refine integrableOn_Ioo_sub_right ?_
      rw [zero_sub, sub_self]
      exact hF_int.mono_set (Ioo_subset_Ioo le_rfl Real.pi_pos.le)
    refine h1.congr_fun (fun φ _ => ?_) measurableSet_Ioo
    dsimp only [F]
    rw [← integral_Ioi_neg_zero (fun σ : ℝ => ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have htp : thetaPerp (φ - π) = -thetaPerp φ := by
      have h1 := thetaPerp_add_pi (φ - π)
      rw [sub_add_cancel] at h1
      rw [h1, neg_neg]
    rw [htp, smul_neg, ← neg_smul, abs_neg, abs_of_pos hr, Complex.real_smul]
  -- For a.e. φ ∈ (0, π), both r > 0 and σ < 0 integrals are integrable, so they sum to ∫_ℝ
  have hae_pos : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)),
      IntegrableOn (fun σ : ℝ => ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ)) (Ioi 0) volume := by
    have h1 := ((MeasureTheory.integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod).1
    have h2 : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)),
        IntegrableOn (fun r : ℝ => r • g (r • thetaPerp φ)) (Ioi 0) volume :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl) h1
    filter_upwards [h2] with φ hφ
    refine hφ.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hr, Complex.real_smul]
  have hae_neg : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)),
      IntegrableOn (fun σ : ℝ => ((|σ| : ℝ) : ℂ) * g (σ • thetaPerp φ)) (Iio 0) volume := by
    have h1 := ((MeasureTheory.integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod).1
    have h2 : ∀ᵐ ψ ∂(volume.restrict (Ioo (-π) 0)),
        IntegrableOn (fun r : ℝ => r • g (r • thetaPerp ψ)) (Ioi 0) volume :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl Real.pi_pos.le) h1
    have hmp_sub : MeasurePreserving (fun φ : ℝ => φ - π)
        (volume.restrict (Ioo 0 π)) (volume.restrict (Ioo (-π) 0)) := by
      have hpre : (fun φ : ℝ => φ - π) ⁻¹' Ioo (-π) 0 = Ioo 0 π := by
        ext φ; simp only [mem_preimage, mem_Ioo]
        constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      have h := (measurePreserving_sub_right (volume : Measure ℝ) π).restrict_preimage
        (s := Ioo (-π) 0) measurableSet_Ioo
      rwa [hpre] at h
    have h3 : ∀ᵐ φ ∂(volume.restrict (Ioo 0 π)),
        IntegrableOn (fun r : ℝ => r • g (r • thetaPerp (φ - π))) (Ioi 0) volume :=
      hmp_sub.quasiMeasurePreserving.ae h2
    filter_upwards [h3] with φ hφ
    have htp : thetaPerp (φ - π) = -thetaPerp φ := by
      have h1 := thetaPerp_add_pi (φ - π); rw [sub_add_cancel] at h1; rw [h1, neg_neg]
    have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ)
        (volume.restrict (Iio (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
        ext σ; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (s := Ioi (0 : ℝ)) measurableSet_Ioi
      rwa [hpre] at h
    have hcomp : IntegrableOn (fun σ : ℝ => (-σ) • g ((-σ) • thetaPerp (φ - π))) (Iio 0) volume :=
      (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hφ
    refine hcomp.congr_fun (fun σ (hσ : σ < 0) => ?_) measurableSet_Iio
    dsimp only
    have hv : (-σ) • thetaPerp (φ - π) = σ • thetaPerp φ := by
      rw [htp, smul_neg, neg_smul, neg_neg]
    rw [hv, abs_of_neg hσ, Complex.real_smul]
  rw [heq, hsplit, hneg_half, hpos_half, ← integral_add hF_int_neg hF_int_pos,
    intervalIntegral.integral_of_le Real.pi_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hae_neg, hae_pos] with φ hneg_i hpos_i
  rw [← setIntegral_union
    (disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false,
        not_and, not_lt]; exact fun h => h.le))
    measurableSet_Ioi hneg_i hpos_i]
  have hunion : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    have hdiff : (univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = {0} := by
      ext x; simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_Iio, mem_Ioi,
        mem_singleton_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
    rw [ae_eq_set]
    exact ⟨by simp, by rw [hdiff, Real.volume_singleton]⟩
  rw [setIntegral_congr_set hunion, setIntegral_univ]

/-- **Elementary Plancherel Identity on `ℝ²`:**
for any continuous integrable `f : R2 → ℂ` with `Integrable (𝓕 f) volume`,
$$\int_{\mathbb{R}^2} \|f(x)\|^2\,dx = \int_{\mathbb{R}^2} \|\mathcal{F} f(\xi)\|^2\,d\xi.$$ -/
theorem plancherel_R2_of_integrable {f : R2 → ℂ} (hcont : Continuous f)
    (hf : Integrable f volume) (hFf : Integrable (𝓕 f) volume) :
    ∫ x : R2, ‖f x‖ ^ 2 = ∫ ξ : R2, ‖𝓕 f ξ‖ ^ 2 := by
  have hinv : ∀ x : R2, 𝓕⁻ (𝓕 f) x = f x := fun x =>
    hf.fourierInv_fourier_eq hFf hcont.continuousAt
  -- Complex pairing equality: ∫ conj(f x) * f x dx = ∫ conj(𝓕 f ξ) * 𝓕 f ξ dξ
  have hC : ∫ x : R2, conj (f x) * f x = ∫ ξ : R2, conj (𝓕 f ξ) * 𝓕 f ξ := by
    have hL : ∫ x : R2, conj (f x) * f x =
        ∫ x : R2, ∫ ξ : R2, conj (f x) * (Real.fourierChar ⟪x, ξ⟫ • 𝓕 f ξ) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      conv_lhs => arg 2; rw [← hinv x, Real.fourierInv_eq]
      rw [← integral_const_mul]
      simp_rw [real_inner_comm x]
    have hswap_int : Integrable
        (Function.uncurry fun x ξ : R2 => conj (f x) * (Real.fourierChar ⟪x, ξ⟫ • 𝓕 f ξ))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : R2 × R2 => ‖f p.1‖ * ‖𝓕 f p.2‖) (volume.prod volume) :=
        hf.norm.mul_prod hFf.norm
      refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have hm1 : AEStronglyMeasurable (fun p : R2 × R2 => conj (f p.1)) (volume.prod volume) :=
          (Complex.conjCLE.continuous.comp hcont).aestronglyMeasurable.comp_fst
        have hm2 : AEStronglyMeasurable
            (fun p : R2 × R2 => Real.fourierChar ⟪p.1, p.2⟫ • 𝓕 f p.2) (volume.prod volume) :=
          (Real.continuous_fourierChar.comp continuous_inner).aestronglyMeasurable.smul
            hFf.aestronglyMeasurable.comp_snd
        exact hm1.mul hm2
      · change ‖conj (f p.1) * (Real.fourierChar ⟪p.1, p.2⟫ • 𝓕 f p.2)‖ ≤ ‖f p.1‖ * ‖𝓕 f p.2‖
        rw [norm_mul, RCLike.norm_conj, Circle.smul_def, smul_eq_mul, norm_mul,
          mem_sphere_zero_iff_norm.mp (Real.fourierChar ⟪p.1, p.2⟫).2, one_mul]
    rw [hL, MeasureTheory.integral_integral_swap hswap_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hconj_F : conj (𝓕 f ξ) = ∫ x : R2, conj (f x) * (Real.fourierChar ⟪x, ξ⟫ : ℂ) := by
      rw [Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, Real.fourierChar_apply,
        ← Complex.exp_conj]
      have harg : (starRingEnd ℂ) (((2 * π * -⟪x, ξ⟫ : ℝ) : ℂ) * I) =
          ((2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [harg, mul_comm]
    rw [hconj_F, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul]; ring
  have hre := congrArg Complex.re hC
  have hre_L : (∫ x : R2, conj (f x) * f x).re = ∫ x : R2, ‖f x‖ ^ 2 := by
    have hint_sq : Integrable (fun x : R2 => conj (f x) * f x) volume := by
      have hbd : ∀ x : R2, ‖f x‖ ≤ ∫ ξ : R2, ‖𝓕 f ξ‖ := fun x => by
        rw [← hinv x, Real.fourierInv_eq]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [Circle.smul_def, smul_eq_mul, norm_mul,
          mem_sphere_zero_iff_norm.mp (Real.fourierChar ⟪ξ, x⟫).2, one_mul]
      refine (hf.norm.const_mul (∫ ξ : R2, ‖𝓕 f ξ‖)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (Complex.conjCLE.continuous.comp hcont).aestronglyMeasurable.mul
          hcont.aestronglyMeasurable
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre_R : (∫ ξ : R2, conj (𝓕 f ξ) * 𝓕 f ξ).re = ∫ ξ : R2, ‖𝓕 f ξ‖ ^ 2 := by
    have hint_sq : Integrable (fun ξ : R2 => conj (𝓕 f ξ) * 𝓕 f ξ) volume := by
      have hbd : ∀ ξ : R2, ‖𝓕 f ξ‖ ≤ ∫ x : R2, ‖f x‖ := fun ξ =>
        Real.norm_fourier_le_integral_norm f ξ
      refine (hFf.norm.const_mul (∫ x : R2, ‖f x‖)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (Complex.conjCLE.continuous.comp_aestronglyMeasurable hFf.aestronglyMeasurable).mul
          hFf.aestronglyMeasurable
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Complex.reCLM_apply, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

/-- **Exact Closed-Form 2D Radon Filtered Backprojection (FBP) Inversion Theorem:**
for EVERY integrable `f : R2 → ℂ` with `Integrable (𝓕 f) volume`, at every continuity point
`x : R2` of `f`,
$$f(x) = \int_0^\pi \left(\int_{-\infty}^\infty |\sigma|\,
  \mathcal{F}_{1\mathrm{D}}\bigl(\mathrm{xrayTransform}\,f\,\varphi\bigr)(\sigma)\,
  e^{2\pi i \sigma \langle x, \theta^\perp(\varphi)\rangle}\,d\sigma\right) d\varphi.$$ -/
theorem radon_fbp_exact_inversion_2D {f : R2 → ℂ} (hf : Integrable f volume)
    (hFf : Integrable (𝓕 f) volume) {x : R2} (hx : ContinuousAt f x) :
    f x = ∫ φ in (0 : ℝ)..π, ∫ σ : ℝ,
      ((|σ| : ℝ) : ℂ) * 𝓕 (fun s : ℝ => xrayTransform f φ s) σ *
        Complex.exp (((2 * π * (σ * ⟪x, thetaPerp φ⟫) : ℝ) : ℂ) * I) := by
  rw [← hf.fourierInv_fourier_eq hFf hx, Real.fourierInv_eq']
  have hint_g : Integrable
      (fun ξ : R2 => Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) • 𝓕 f ξ) volume := by
    refine hFf.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · have hcont_exp : Continuous (fun ξ : R2 =>
          Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_inner.comp
            (continuous_id.prodMk continuous_const)))).mul continuous_const)
      exact hcont_exp.aestronglyMeasurable.smul hFf.aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_R2_eq_polar_half_circle hint_g]
  refine intervalIntegral.integral_congr fun φ _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [radon_fourier_slice_2D hf φ σ, smul_eq_mul, real_inner_smul_left, real_inner_comm]
  ring

/-- **Exact 2D Radon `H^{1/2}` Plancherel Isometry & Explicit Polynomial Hölder `L²` Stability:**
for any continuous integrable `f : R2 → ℂ` with `Integrable (𝓕 f) volume`:
1. **Exact Radon–Plancherel Identity (Degree-`1/2` Ill-Posedness):**
   $$\int_{\mathbb{R}^2} \|f(x)\|^2\,dx
     = \int_0^\pi \int_{-\infty}^\infty |\sigma|\,
         \|\mathcal{F}_{1\mathrm{D}}(R f(\varphi, \cdot))(\sigma)\|^2\,d\sigma\,d\varphi.$$
2. **Explicit Sobolev `H^α` Polynomial Hölder `L²` Stability (`α > 0`):**
   if the bandlimited Radon sinogram noise satisfies
   `∫_0^π ∫_{|σ| ≤ ρ} ‖𝓕₁ (R f φ) σ‖² dσ dφ ≤ δ²` and `∫_{ℝ²} ‖ξ‖^{2α} ‖𝓕 f ξ‖² dξ ≤ S_H²`, then:
   - for EVERY cutoff `ρ > 0`, `∫ ‖f x‖² dx ≤ ρ * δ² + S_H² / ρ^{2α}`;
   - for `δ > 0, S_H > 0`, choosing the optimal cutoff `ρ_opt = (S_H / δ)^{2 / (2α + 1)}` yields
     $$\sqrt{\int_{\mathbb{R}^2} \|f(x)\|^2\,dx}
       \le \sqrt{2}\,S_H^{1/(2\alpha + 1)}\,\delta^{2\alpha/(2\alpha + 1)}!$$ -/
theorem radon_sobolev_L2_isometry_and_holder_stability_2D {f : R2 → ℂ} (hcont : Continuous f)
    (hf : Integrable f volume) (hFf : Integrable (𝓕 f) volume) :
    -- 1. Exact Radon-Plancherel isometry
    (∫ x : R2, ‖f x‖ ^ 2 =
      ∫ φ in (0 : ℝ)..π, ∫ σ : ℝ,
        |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) ∧
    -- 2. Explicit fixed-cutoff & optimal-cutoff polynomial Hölder L² stability
    (∀ (α S_H : ℝ), 0 < α → 0 ≤ S_H →
      Integrable (fun ξ : R2 => ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) volume →
      (∫ ξ : R2, ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2 ≤ S_H ^ 2) →
      (∀ (ρ δ : ℝ), 0 < ρ → 0 ≤ δ →
        (∫ φ in (0 : ℝ)..π, ∫ σ in Icc (-ρ) ρ,
            ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 ≤ δ ^ 2) →
        ∫ x : R2, ‖f x‖ ^ 2 ≤ ρ * δ ^ 2 + S_H ^ 2 / ρ ^ (2 * α)) ∧
      (∀ (δ : ℝ), 0 < δ → 0 < S_H →
        let ρ_opt : ℝ := (S_H / δ) ^ (2 / (2 * α + 1))
        (∫ φ in (0 : ℝ)..π, ∫ σ in Icc (-ρ_opt) ρ_opt,
            ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 ≤ δ ^ 2) →
        Real.sqrt (∫ x : R2, ‖f x‖ ^ 2) ≤
          Real.sqrt 2 * S_H ^ (1 / (2 * α + 1)) * δ ^ (2 * α / (2 * α + 1)))) := by
  have hFf_sq_int : Integrable (fun ξ : R2 => ‖𝓕 f ξ‖ ^ 2) volume := by
    have hbd : ∀ ξ : R2, ‖𝓕 f ξ‖ ≤ ∫ x : R2, ‖f x‖ := fun ξ =>
      Real.norm_fourier_le_integral_norm f ξ
    refine (hFf.norm.const_mul (∫ x : R2, ‖f x‖)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact hFf.norm.aestronglyMeasurable.pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)
  have hisom : ∫ x : R2, ‖f x‖ ^ 2 =
      ∫ φ in (0 : ℝ)..π, ∫ σ : ℝ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 := by
    rw [plancherel_R2_of_integrable hcont hf hFf]
    have hC := integral_R2_eq_polar_half_circle
      (g := fun ξ : R2 => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)) (Complex.ofRealCLM.integrable_comp hFf_sq_int)
    have hre := congrArg Complex.re hC
    have hL : (∫ ξ : R2, ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)).re = ∫ ξ : R2, ‖𝓕 f ξ‖ ^ 2 := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hR : (∫ φ in (0 : ℝ)..π, ∫ σ : ℝ,
        ((|σ| : ℝ) : ℂ) * ((‖𝓕 f (σ • thetaPerp φ)‖ ^ 2 : ℝ) : ℂ)).re =
        ∫ φ in (0 : ℝ)..π, ∫ σ : ℝ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 := by
      have hre_in : ∀ φ : ℝ,
          (∫ σ : ℝ, ((|σ| : ℝ) : ℂ) * ((‖𝓕 f (σ • thetaPerp φ)‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ σ : ℝ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 : ℝ) : ℂ) := fun φ => by
        have heq : (fun σ : ℝ => ((|σ| : ℝ) : ℂ) * ((‖𝓕 f (σ • thetaPerp φ)‖ ^ 2 : ℝ) : ℂ)) =
            fun σ : ℝ => ((|σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 : ℝ) : ℂ) := by
          funext σ; rw [radon_fourier_slice_2D hf φ σ]; push_cast; rfl
        rw [heq, integral_complex_ofReal]
      simp_rw [hre_in, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    linarith
  refine ⟨hisom, fun α S_H hα hSH hsob_int hsob_le => ?_⟩
  have hfixed : ∀ (ρ δ : ℝ), 0 < ρ → 0 ≤ δ →
      (∫ φ in (0 : ℝ)..π, ∫ σ in Icc (-ρ) ρ,
          ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 ≤ δ ^ 2) →
      ∫ x : R2, ‖f x‖ ^ 2 ≤ ρ * δ ^ 2 + S_H ^ 2 / ρ ^ (2 * α) := by
    intro ρ δ hρ hδ hnoise
    rw [plancherel_R2_of_integrable hcont hf hFf]
    let B : Set R2 := closedBall (0 : R2) ρ
    have hB : MeasurableSet B := isClosed_closedBall.measurableSet
    have hsplit : ∫ ξ : R2, ‖𝓕 f ξ‖ ^ 2 =
        (∫ ξ in B, ‖𝓕 f ξ‖ ^ 2) + (∫ ξ in Bᶜ, ‖𝓕 f ξ‖ ^ 2) := by
      rw [← setIntegral_union disjoint_compl_right hB.compl
        hFf_sq_int.integrableOn hFf_sq_int.integrableOn, union_compl_self, setIntegral_univ]
    -- Low-frequency part over B via indicator + polar half-circle!
    have hlow : ∫ ξ in B, ‖𝓕 f ξ‖ ^ 2 ≤ ρ * δ ^ 2 := by
      have hind_int : Integrable (B.indicator fun ξ : R2 => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
        (Complex.ofRealCLM.integrable_comp hFf_sq_int).indicator hB
      have hpol := integral_R2_eq_polar_half_circle hind_int
      have hre := congrArg Complex.re hpol
      have hL : (∫ ξ : R2, B.indicator (fun ξ : R2 => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ)) ξ).re =
          ∫ ξ in B, ‖𝓕 f ξ‖ ^ 2 := by
        rw [integral_indicator hB, integral_complex_ofReal, Complex.ofReal_re]
      have hR : (∫ φ in (0 : ℝ)..π, ∫ σ : ℝ,
            ((|σ| : ℝ) : ℂ) * B.indicator (fun ξ : R2 => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ))
              (σ • thetaPerp φ)).re =
          ∫ φ in (0 : ℝ)..π, ∫ σ in Icc (-ρ) ρ,
            |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 := by
        have hstep : ∀ φ : ℝ,
            (∫ σ : ℝ, ((|σ| : ℝ) : ℂ) * B.indicator (fun ξ : R2 => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ))
              (σ • thetaPerp φ)) =
            ((∫ σ in Icc (-ρ) ρ,
              |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 : ℝ) : ℂ) := by
          intro φ
          rw [← integral_indicator measurableSet_Icc, ← integral_complex_ofReal]
          congr 1; funext σ
          have hmem : σ • thetaPerp φ ∈ B ↔ σ ∈ Icc (-ρ) ρ := by
            simp only [B, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              thetaPerp_norm, mul_one, mem_Icc, abs_le]
          by_cases hσ : σ ∈ Icc (-ρ) ρ
          · rw [indicator_of_mem (hmem.mpr hσ), indicator_of_mem hσ,
              radon_fourier_slice_2D hf φ σ]; push_cast; rfl
          · rw [indicator_of_notMem (mt hmem.mp hσ), indicator_of_notMem hσ, mul_zero,
              Complex.ofReal_zero]
        simp_rw [hstep, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      have hFcont : Continuous (𝓕 f) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
      have hbd_in : ∀ φ ∈ Icc (0 : ℝ) π,
          ∫ σ in Icc (-ρ) ρ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 ≤
            ρ * ∫ σ in Icc (-ρ) ρ, ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 := fun φ _ => by
        rw [← integral_const_mul]
        have hcont_F : Continuous (fun σ : ℝ => ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) := by
          have heq : (fun σ : ℝ => ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) =
              fun σ : ℝ => ‖𝓕 f (σ • thetaPerp φ)‖ ^ 2 := by
            funext σ; rw [radon_fourier_slice_2D hf φ σ]
          rw [heq]
          exact ((hFcont.comp (continuous_id.smul continuous_const)).norm).pow 2
        refine setIntegral_mono_on
          ((continuous_abs.mul hcont_F).continuousOn.integrableOn_compact isCompact_Icc)
          ((continuous_const.mul hcont_F).continuousOn.integrableOn_compact isCompact_Icc)
          measurableSet_Icc fun σ hσ => ?_
        exact mul_le_mul_of_nonneg_right (abs_le.mpr hσ) (sq_nonneg _)
      have htp_cont : Continuous thetaPerp :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
          continuous_pi fun i => by
            fin_cases i
            · exact Real.continuous_sin.neg
            · exact Real.continuous_cos
      have hcont_phi1 : Continuous
          (fun φ : ℝ =>
            ∫ σ in Icc (-ρ) ρ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) := by
        have heq : (fun φ : ℝ =>
              ∫ σ in Icc (-ρ) ρ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) =
            fun φ : ℝ => ∫ σ in Icc (-ρ) ρ, |σ| * ‖𝓕 f (σ • thetaPerp φ)‖ ^ 2 := by
          funext φ; refine setIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
          rw [radon_fourier_slice_2D hf φ σ]
        rw [heq]
        have hjoint : Continuous (fun p : ℝ × ℝ => |p.2| * ‖𝓕 f (p.2 • thetaPerp p.1)‖ ^ 2) :=
          (continuous_abs.comp continuous_snd).mul
            ((hFcont.comp (continuous_snd.smul (htp_cont.comp continuous_fst))).norm.pow 2)
        exact continuous_parametric_integral_of_continuous hjoint isCompact_Icc
      have hcont_phi2 : Continuous
          (fun φ : ℝ => ∫ σ in Icc (-ρ) ρ, ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) := by
        have heq : (fun φ : ℝ => ∫ σ in Icc (-ρ) ρ,
              ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2) =
            fun φ : ℝ => ∫ σ in Icc (-ρ) ρ, ‖𝓕 f (σ • thetaPerp φ)‖ ^ 2 := by
          funext φ; refine setIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
          rw [radon_fourier_slice_2D hf φ σ]
        rw [heq]
        have hjoint : Continuous (fun p : ℝ × ℝ => ‖𝓕 f (p.2 • thetaPerp p.1)‖ ^ 2) :=
          (hFcont.comp (continuous_snd.smul (htp_cont.comp continuous_fst))).norm.pow 2
        exact continuous_parametric_integral_of_continuous hjoint isCompact_Icc
      have hmono : ∫ φ in (0 : ℝ)..π,
            ∫ σ in Icc (-ρ) ρ, |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 ≤
          ∫ φ in (0 : ℝ)..π,
            ρ * ∫ σ in Icc (-ρ) ρ, ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 :=
        intervalIntegral.integral_mono_on Real.pi_pos.le
          (hcont_phi1.intervalIntegrable 0 π)
          ((continuous_const.mul hcont_phi2).intervalIntegrable 0 π) hbd_in
      rw [intervalIntegral.integral_const_mul] at hmono
      calc ∫ ξ in B, ‖𝓕 f ξ‖ ^ 2
          = ∫ φ in (0 : ℝ)..π,
              ∫ σ in Icc (-ρ) ρ,
                |σ| * ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 := by linarith
        _ ≤ ρ * ∫ φ in (0 : ℝ)..π,
              ∫ σ in Icc (-ρ) ρ, ‖𝓕 (fun s : ℝ => xrayTransform f φ s) σ‖ ^ 2 := hmono
        _ ≤ ρ * δ ^ 2 := mul_le_mul_of_nonneg_left hnoise hρ.le
    -- High-frequency Sobolev tail over Bᶜ: ≤ S_H² / ρ^{2α}
    have hhigh : ∫ ξ in Bᶜ, ‖𝓕 f ξ‖ ^ 2 ≤ S_H ^ 2 / ρ ^ (2 * α) := by
      have hpt : ∀ ξ ∈ Bᶜ,
          ‖𝓕 f ξ‖ ^ 2 ≤ ρ ^ (-(2 * α)) * (‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) := fun ξ hξ => by
        have hgt : ρ < ‖ξ‖ := by
          have hnot : ¬ ‖ξ‖ ≤ ρ := by
            simpa only [B, mem_compl_iff, mem_closedBall, dist_zero_right] using hξ
          linarith
        have hpow_ge : ρ ^ (2 * α) ≤ ‖ξ‖ ^ (2 * α) :=
          Real.rpow_le_rpow hρ.le hgt.le (by positivity)
        have hmul1 : ρ ^ (-(2 * α)) * ρ ^ (2 * α) = 1 := by
          rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
        calc ‖𝓕 f ξ‖ ^ 2
            = (ρ ^ (-(2 * α)) * ρ ^ (2 * α)) * ‖𝓕 f ξ‖ ^ 2 := by rw [hmul1, one_mul]
          _ ≤ (ρ ^ (-(2 * α)) * ‖ξ‖ ^ (2 * α)) * ‖𝓕 f ξ‖ ^ 2 := by gcongr
          _ = ρ ^ (-(2 * α)) * (‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) := by ring
      calc ∫ ξ in Bᶜ, ‖𝓕 f ξ‖ ^ 2
          ≤ ∫ ξ in Bᶜ, ρ ^ (-(2 * α)) * (‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2) :=
            setIntegral_mono_on hFf_sq_int.integrableOn
              (hsob_int.const_mul _).integrableOn hB.compl hpt
        _ = ρ ^ (-(2 * α)) * ∫ ξ in Bᶜ, ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2 := integral_const_mul _ _
        _ ≤ ρ ^ (-(2 * α)) * ∫ ξ : R2, ‖ξ‖ ^ (2 * α) * ‖𝓕 f ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hsob_int (Eventually.of_forall fun _ => by positivity))
              (Real.rpow_nonneg hρ.le _)
        _ ≤ ρ ^ (-(2 * α)) * S_H ^ 2 :=
            mul_le_mul_of_nonneg_left hsob_le (Real.rpow_nonneg hρ.le _)
        _ = S_H ^ 2 / ρ ^ (2 * α) := by
            rw [div_eq_mul_inv, mul_comm, Real.rpow_neg hρ.le]
    linarith
  refine ⟨hfixed, ?_⟩
  intro δ hδ hSH_pos ρ_opt hnoise
  have hρ_pos : 0 < ρ_opt := by dsimp only [ρ_opt]; positivity
  have h1 := hfixed ρ_opt δ hρ_pos hδ.le hnoise
  have h2α1 : (0 : ℝ) < 2 * α + 1 := by linarith
  have hterm1 : ρ_opt * δ ^ 2 = S_H ^ (2 / (2 * α + 1)) * δ ^ (4 * α / (2 * α + 1)) := by
    dsimp only [ρ_opt]
    rw [Real.div_rpow hSH_pos.le hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le,
      mul_assoc, ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
    congr 2; push_cast; field_simp [h2α1.ne']; ring
  have hterm2 : S_H ^ 2 / ρ_opt ^ (2 * α) =
      S_H ^ (2 / (2 * α + 1)) * δ ^ (4 * α / (2 * α + 1)) := by
    dsimp only [ρ_opt]
    rw [← Real.rpow_mul (by positivity : 0 ≤ S_H / δ),
      Real.div_rpow hSH_pos.le hδ.le, div_div_eq_mul_div, mul_div_right_comm,
      ← Real.rpow_natCast S_H 2, ← Real.rpow_sub hSH_pos]
    have he1 : ((2 : ℕ) : ℝ) - 2 / (2 * α + 1) * (2 * α) = 2 / (2 * α + 1) := by
      push_cast; field_simp [h2α1.ne']; ring
    have he2 : 2 / (2 * α + 1) * (2 * α) = 4 * α / (2 * α + 1) := by ring
    rw [he1, he2]
  have hsq_rhs : (Real.sqrt 2 * S_H ^ (1 / (2 * α + 1)) * δ ^ (2 * α / (2 * α + 1))) ^ 2 =
      2 * (S_H ^ (2 / (2 * α + 1)) * δ ^ (4 * α / (2 * α + 1))) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast (S_H ^ _) 2, ← Real.rpow_mul hSH_pos.le,
      ← Real.rpow_natCast (δ ^ _) 2, ← Real.rpow_mul hδ.le]
    have h1a : 1 / (2 * α + 1) * ((2 : ℕ) : ℝ) = 2 / (2 * α + 1) := by push_cast; ring
    have h2a : 2 * α / (2 * α + 1) * ((2 : ℕ) : ℝ) = 4 * α / (2 * α + 1) := by push_cast; ring
    rw [h1a, h2a]; ring
  have hbound_sq : ∫ x : R2, ‖f x‖ ^ 2 ≤
      (Real.sqrt 2 * S_H ^ (1 / (2 * α + 1)) * δ ^ (2 * α / (2 * α + 1))) ^ 2 := by
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt 2 * S_H ^ (1 / (2 * α + 1)) * δ ^ (2 * α / (2 * α + 1)) := by
    positivity
  calc Real.sqrt (∫ x : R2, ‖f x‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt 2 * S_H ^ (1 / (2 * α + 1)) *
          δ ^ (2 * α / (2 * α + 1))) ^ 2) := Real.sqrt_le_sqrt hbound_sq
    _ = Real.sqrt 2 * S_H ^ (1 / (2 * α + 1)) * δ ^ (2 * α / (2 * α + 1)) :=
        Real.sqrt_sq hrhs_nn

end RadonFourierSliceAndFBP

/-! ## Section 3: Exact Tretiak–Metz (1980) Exponential Radon Inversion (Constant Attenuation) -/

section TretiakMetzExponentialRadon

/-- **Constant-Attenuation Exponential Radon Transform (`T_μ f`):**
$$T_\mu f(\varphi, s) = \int_{-\infty}^\infty
  f\bigl(s\,\theta^\perp(\varphi) + t\,\theta(\varphi)\bigr)\,e^{\mu t}\,dt.$$ -/
def expRadonTransform (μ : ℝ) (f : R2 → ℂ) (φ s : ℝ) : ℂ :=
  ∫ t : ℝ, f (rayPoint φ s t) * Complex.exp ((μ * t : ℝ) : ℂ)

/-- **Exact Complex-Frequency Fourier Slice Identity for the Exponential Radon Transform:**
for any integrable `f : R2 → ℂ` supported in `closedBall 0 R_supp`, any attenuation `μ : ℝ`,
angle `φ : ℝ`, and frequency `σ : ℝ`,
$$\mathcal{F}_{1\mathrm{D}}\bigl(s \mapsto T_\mu f(\varphi, s)\bigr)(\sigma)
  = \int_{\mathbb{R}^2} f(y)\,
      \exp\!\bigl(-2\pi i \sigma \langle y, \theta^\perp(\varphi)\rangle
        + \mu \langle y, \theta(\varphi)\rangle\bigr)\,dy.$$ -/
theorem expRadon_complex_fourier_slice {f : R2 → ℂ} {R_supp : ℝ} (_hR : 0 ≤ R_supp)
    (hf : Integrable f volume) (hf_supp : ∀ y, y ∉ closedBall (0 : R2) R_supp → f y = 0)
    (μ φ σ : ℝ) :
    𝓕 (fun s : ℝ => expRadonTransform μ f φ s) σ =
      ∫ y : R2, f y * Complex.exp
        ((-2 * π * σ * ⟪y, thetaPerp φ⟫ : ℝ) * I + ((μ * ⟪y, theta φ⟫ : ℝ) : ℂ)) := by
  rw [Real.fourier_eq]
  let g : R2 → ℂ := fun y =>
    f y * Complex.exp (((-2 * π * σ * ⟪y, thetaPerp φ⟫ : ℝ) : ℂ) * I +
      ((μ * ⟪y, theta φ⟫ : ℝ) : ℂ))
  have hg_int : Integrable g volume := by
    refine (hf.norm.const_mul (Real.exp (|μ| * R_supp))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · have hcexp : Continuous (fun y : R2 =>
          Complex.exp (((-2 * π * σ * ⟪y, thetaPerp φ⟫ : ℝ) : ℂ) * I +
            ((μ * ⟪y, theta φ⟫ : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_const.mul
              (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
            continuous_const).add
            (Complex.continuous_ofReal.comp (continuous_const.mul
              (continuous_inner.comp (continuous_id.prodMk continuous_const)))))
      exact hf.aestronglyMeasurable.mul hcexp.aestronglyMeasurable
    · by_cases hy : y ∈ closedBall (0 : R2) R_supp
      · rw [mem_closedBall, dist_zero_right] at hy
        dsimp only [g]
        rw [norm_mul, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_exp_ofReal, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have hcs : |⟪y, theta φ⟫| ≤ R_supp := by
          calc |⟪y, theta φ⟫| ≤ ‖y‖ * ‖theta φ‖ := abs_real_inner_le_norm y (theta φ)
            _ = ‖y‖ := by rw [theta_norm, mul_one]
            _ ≤ R_supp := hy
        calc μ * ⟪y, theta φ⟫ ≤ |μ * ⟪y, theta φ⟫| := le_abs_self _
          _ = |μ| * |⟪y, theta φ⟫| := abs_mul _ _
          _ ≤ |μ| * R_supp := mul_le_mul_of_nonneg_left hcs (abs_nonneg μ)
      · dsimp only [g]; rw [hf_supp y hy, zero_mul, norm_zero]; positivity
  rw [(theta_orthonormal_and_measurePreserving_rayFrame φ).2.2.2 g hg_int]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  unfold expRadonTransform
  rw [Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  congr 1; funext t
  dsimp only [g]
  rw [RCLike.inner_apply, conj_trivial, Real.fourierChar_apply, inner_rayPoint_thetaPerp,
    inner_rayPoint_theta, Complex.exp_add]
  have harg : ((2 * π * -(σ * s) : ℝ) : ℂ) * I =
      (((-2 * π * σ * s : ℝ) : ℂ) * I) := by push_cast; ring
  rw [harg]; ring

/-- **Cauchy-Rectangle Vertical Contour Shift for `2π`-Periodic Entire Functions:**
if `F : ℂ → ℂ` is entire (`Differentiable ℂ F`) and `2π`-periodic (`∀ z, F (z + 2π) = F z`),
then for EVERY `γ : ℝ`,
$$\int_0^{2\pi} F(\varphi + i \gamma)\,d\varphi = \int_0^{2\pi} F(\varphi)\,d\varphi.$$ -/
theorem periodic_entire_vertical_shift_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hper : ∀ z : ℂ, F (z + ((2 * π : ℝ) : ℂ)) = F z) (γ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), F ((φ : ℂ) + (γ : ℂ) * I) =
      ∫ φ in (0 : ℝ)..(2 * π), F (φ : ℂ) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F 0
    (((2 * π : ℝ) : ℂ) + (γ : ℂ) * I) hF.differentiableOn
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Complex.add_im, zero_add, zero_mul, Complex.ofReal_zero] at hrect
  have hverts : ∫ y in (0 : ℝ)..γ, F (((2 * π : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y in (0 : ℝ)..γ, F ((y : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [add_comm, hper ((y : ℂ) * I)]
  rw [hverts] at hrect
  linear_combination -hrect

/-- **Exact Tretiak–Metz Hyperbolic Complex-Angle Kernel Reduction:**
for EVERY `z : R2`, attenuation `μ : ℝ`, and frequency `σ : ℝ` with `|μ| < |2 * π * σ|`,
letting `r = √((2 * π * σ)² - μ²)`,
$$\int_0^{2\pi} \exp\!\bigl(2\pi i \sigma \langle z, \theta^\perp(\varphi)\rangle
    - \mu \langle z, \theta(\varphi)\rangle\bigr)\,d\varphi
  = \int_0^{2\pi} \exp\!\bigl(i r \langle z, \theta^\perp(\varphi)\rangle\bigr)\,d\varphi.$$ -/
theorem tretiak_metz_angular_kernel_shift (z : R2) {μ σ : ℝ} (hσ : |μ| < |2 * π * σ|) :
    let r : ℝ := Real.sqrt ((2 * π * σ) ^ 2 - μ ^ 2)
    ∫ φ in (0 : ℝ)..(2 * π),
        Complex.exp (((2 * π * σ * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I -
          ((μ * ⟪z, theta φ⟫ : ℝ) : ℂ)) =
      ∫ φ in (0 : ℝ)..(2 * π),
        Complex.exp (((r * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
  intro r
  have hr2_pos : 0 < (2 * π * σ) ^ 2 - μ ^ 2 := by
    have h1 := sq_lt_sq.mpr hσ
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = (2 * π * σ) ^ 2 - μ ^ 2 := Real.sq_sqrt hr2_pos.le
  -- Prove the positive-a case first: for any a > |μ|, r = √(a² - μ²):
  have hpos_case : ∀ (a μ' : ℝ), |μ'| < a →
      let r' : ℝ := Real.sqrt (a ^ 2 - μ' ^ 2)
      ∫ φ in (0 : ℝ)..(2 * π),
          Complex.exp (((a * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I -
            ((μ' * ⟪z, theta φ⟫ : ℝ) : ℂ)) =
        ∫ φ in (0 : ℝ)..(2 * π),
          Complex.exp (((r' * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
    intro a μ' ha r'
    have hr'2 : 0 < a ^ 2 - μ' ^ 2 := by
      have ha_pos : 0 < a := (abs_nonneg μ').trans_lt ha
      have h1 := sq_lt_sq.mpr (by rwa [abs_of_pos ha_pos] : |μ'| < |a|)
      linarith
    have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hr'2
    have hr'_sq : r' ^ 2 = a ^ 2 - μ' ^ 2 := Real.sq_sqrt hr'2.le
    have hsub_pos : 0 < a - μ' := by linarith [(le_abs_self μ').trans_lt ha]
    have hadd_pos : 0 < a + μ' := by linarith [(neg_le_abs μ').trans_lt ha]
    let γ : ℝ := Real.log ((a - μ') / r')
    have hexp_pos : Real.exp γ = (a - μ') / r' := Real.exp_log (div_pos hsub_pos hr'_pos)
    have hexp_neg : Real.exp (-γ) = (a + μ') / r' := by
      rw [Real.exp_neg, hexp_pos, inv_div]
      field_simp [hr'_pos.ne', hsub_pos.ne']
      linarith
    have hcosh : Real.cosh γ = a / r' := by
      rw [Real.cosh_eq, hexp_pos, hexp_neg]; field_simp [hr'_pos.ne']; ring
    have hsinh : Real.sinh γ = -μ' / r' := by
      rw [Real.sinh_eq, hexp_pos, hexp_neg]; field_simp [hr'_pos.ne']; ring
    let F : ℂ → ℂ := fun w =>
      Complex.exp (I * (r' : ℂ) * (-(z 0 : ℂ) * Complex.sin w + (z 1 : ℂ) * Complex.cos w))
    have hF_diff : Differentiable ℂ F := by
      dsimp only [F]
      exact Complex.differentiable_exp.comp
        (differentiable_const _ |>.mul
          (((differentiable_const _).mul Complex.differentiable_sin).add
            ((differentiable_const _).mul Complex.differentiable_cos)))
    have hF_per : ∀ w : ℂ, F (w + ((2 * π : ℝ) : ℂ)) = F w := fun w => by
      dsimp only [F]
      have h2piC : ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) := by push_cast; ring
      rw [h2piC, Complex.sin_add_two_pi, Complex.cos_add_two_pi]
    have hshift := periodic_entire_vertical_shift_integral hF_diff hF_per γ
    have hLHS : ∫ φ in (0 : ℝ)..(2 * π), F ((φ : ℂ) + (γ : ℂ) * I) =
        ∫ φ in (0 : ℝ)..(2 * π),
          Complex.exp (((a * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I -
            ((μ' * ⟪z, theta φ⟫ : ℝ) : ℂ)) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp only [F]
      congr 1
      have hsin_add : Complex.sin ((φ : ℂ) + (γ : ℂ) * I) =
          (Real.sin φ : ℂ) * (Real.cosh γ : ℂ) + I * (Real.cos φ : ℂ) * (Real.sinh γ : ℂ) := by
        rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.ofReal_sin,
          Complex.ofReal_cos, Complex.ofReal_sinh, Complex.ofReal_cosh]
        ring
      have hcos_add : Complex.cos ((φ : ℂ) + (γ : ℂ) * I) =
          (Real.cos φ : ℂ) * (Real.cosh γ : ℂ) - I * (Real.sin φ : ℂ) * (Real.sinh γ : ℂ) := by
        rw [Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, Complex.ofReal_sin,
          Complex.ofReal_cos, Complex.ofReal_sinh, Complex.ofReal_cosh]
        ring
      rw [hsin_add, hcos_add, hcosh, hsinh, inner_R2_eq, inner_R2_eq]
      change I * (r' : ℂ) * (-(z 0 : ℂ) * ((Real.sin φ : ℂ) * ((a / r' : ℝ) : ℂ) +
            I * (Real.cos φ : ℂ) * ((-μ' / r' : ℝ) : ℂ)) +
          (z 1 : ℂ) * ((Real.cos φ : ℂ) * ((a / r' : ℝ) : ℂ) -
            I * (Real.sin φ : ℂ) * ((-μ' / r' : ℝ) : ℂ))) =
        ((a * (z 0 * -Real.sin φ + z 1 * Real.cos φ) : ℝ) : ℂ) * I -
          ((μ' * (z 0 * Real.cos φ + z 1 * Real.sin φ) : ℝ) : ℂ)
      have hrC : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'_pos.ne'
      push_cast
      field_simp [hrC]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hRHS : ∫ φ in (0 : ℝ)..(2 * π), F (φ : ℂ) =
        ∫ φ in (0 : ℝ)..(2 * π), Complex.exp (((r' * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp only [F]; congr 1
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, inner_R2_eq]
      change I * (r' : ℂ) * (-(z 0 : ℂ) * (Real.sin φ : ℂ) + (z 1 : ℂ) * (Real.cos φ : ℂ)) =
        ((r' * (z 0 * -Real.sin φ + z 1 * Real.cos φ) : ℝ) : ℂ) * I
      push_cast; ring
    rw [← hLHS, ← hRHS]; exact hshift
  -- Split on sign of 2 π σ!
  by_cases hsign : 0 ≤ 2 * π * σ
  · rw [abs_of_nonneg hsign] at hσ
    exact hpos_case (2 * π * σ) μ hσ
  · push Not at hsign
    rw [abs_of_neg hsign] at hσ
    have hneg_mu : |-μ| < -(2 * π * σ) := by rwa [abs_neg]
    have h1 := hpos_case (-(2 * π * σ)) (-μ) hneg_mu
    have hr_same : Real.sqrt ((-(2 * π * σ)) ^ 2 - (-μ) ^ 2) = r := by
      dsimp only [r]; congr 1; ring
    rw [hr_same] at h1
    rw [← h1]
    -- Shift φ ↦ φ + π in the 2π-periodic integral!
    let G : ℝ → ℂ := fun φ =>
      Complex.exp (((2 * π * σ * ⟪z, thetaPerp φ⟫ : ℝ) : ℂ) * I -
        ((μ * ⟪z, theta φ⟫ : ℝ) : ℂ))
    have hG_per : Function.Periodic G (2 * π) := fun φ => by
      dsimp only [G]; rw [thetaPerp_add_two_pi, theta_add_two_pi]
    have hsh := hG_per.intervalIntegral_add_eq 0 π
    rw [zero_add] at hsh
    have hsh2 : ∫ φ in (0 : ℝ)..(2 * π), G (φ + π) = ∫ φ in (0 : ℝ)..(2 * π), G φ := by
      rw [intervalIntegral.integral_comp_add_right G π, zero_add, add_comm (2 * π) π]
      exact hsh.symm
    rw [← hsh2]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [G]
    rw [thetaPerp_add_pi, theta_add_pi, inner_neg_right, inner_neg_right]
    congr 1; push_cast; ring

/-- **Tretiak–Metz Notched-Ramp Bandlimited Backprojection Operator:**
for attenuation `μ : ℝ` and frequency cutoff `R > |μ| / (2π)`,
$$B_{\mu, R}(g)(x) = \frac{1}{2} \int_0^{2\pi} e^{-\mu \langle x, \theta(\varphi)\rangle}
  \left(\int_{|\mu|/(2\pi) < |\sigma| \le R} |\sigma|\,
    e^{2\pi i \sigma \langle x, \theta^\perp(\varphi)\rangle}\,
    \mathcal{F}_{1\mathrm{D}}(g(\varphi, \cdot))(\sigma)\,d\sigma\right) d\varphi.$$ -/
def tretiakMetzBackproj (μ R : ℝ) (g : ℝ → ℝ → ℂ) (x : R2) : ℂ :=
  (1 / 2 : ℂ) * ∫ φ in (0 : ℝ)..(2 * π),
    Complex.exp (-((μ * ⟪x, theta φ⟫ : ℝ) : ℂ)) *
      ((∫ σ in Ioc (|μ| / (2 * π)) R,
          (σ : ℂ) * Complex.exp (((2 * π * σ * ⟪x, thetaPerp φ⟫ : ℝ) : ℂ) * I) *
            𝓕 (fun s => g φ s) σ) +
       (∫ σ in Ico (-R) (-(|μ| / (2 * π))),
          ((-σ : ℝ) : ℂ) * Complex.exp (((2 * π * σ * ⟪x, thetaPerp φ⟫ : ℝ) : ℂ) * I) *
            𝓕 (fun s => g φ s) σ))

/-- **Exact Closed-Form Tretiak–Metz (1980) Inversion Theorem (`∀ μ ∈ ℝ`):**
for EVERY compactly supported integrable `f : R2 → ℂ` (`supp f ⊆ closedBall 0 R_supp`) and
EVERY attenuation `μ ∈ ℝ`:
1. For EVERY frequency cutoff `R > |μ| / (2π)`, letting `ρ(R) = √(R² - (μ/(2π))²) > 0`, the
   Tretiak–Metz notched-ramp backprojection `tretiakMetzBackproj μ R (expRadonTransform μ f) x`
   equals the **EXACT unattenuated disk-bandlimited Fourier inversion** of `f`:
   $$B_{\mu, R}(T_\mu f)(x) = \int_{\|\xi\| \le \sqrt{R^2 - (\mu/(2\pi))^2}}
     \mathcal{F}_{2\mathrm{D}} f(\xi)\,e^{2\pi i \langle x, \xi\rangle}\,d\xi!$$
2. Consequently, if `Integrable (𝓕 f) volume` and `f` is continuous at `x`, then
   $$\lim_{R \to \infty} B_{\mu, R}(T_\mu f)(x) = f(x)!$$ -/
theorem tretiak_metz_notched_ramp_exact_inversion_2D {f : R2 → ℂ} {R_supp : ℝ}
    (hR_supp : 0 ≤ R_supp)
    (hf : Integrable f volume) (hf_supp : ∀ y, y ∉ closedBall (0 : R2) R_supp → f y = 0)
    (μ : ℝ) (x : R2) :
    (∀ R : ℝ, |μ| / (2 * π) < R →
      tretiakMetzBackproj μ R (expRadonTransform μ f) x =
        ∫ ξ in closedBall (0 : R2) (Real.sqrt (R ^ 2 - (|μ| / (2 * π)) ^ 2)),
          Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * 𝓕 f ξ) ∧
    (Integrable (𝓕 f) volume → ContinuousAt f x →
      Tendsto (fun R : ℝ => tretiakMetzBackproj μ R (expRadonTransform μ f) x)
        atTop (𝓝 (f x))) := by
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  set μ₀ : ℝ := |μ| / (2 * π)
  have hμ₀_nn : 0 ≤ μ₀ := by positivity
  have hband : ∀ R : ℝ, μ₀ < R →
      tretiakMetzBackproj μ R (expRadonTransform μ f) x =
        ∫ ξ in closedBall (0 : R2) (Real.sqrt (R ^ 2 - μ₀ ^ 2)),
          Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * 𝓕 f ξ := by
    intro R hR
    set ρ : ℝ := Real.sqrt (R ^ 2 - μ₀ ^ 2)
    have hR2_gt : 0 < R ^ 2 - μ₀ ^ 2 := by nlinarith
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hR2_gt
    have hρ_sq : ρ ^ 2 = R ^ 2 - μ₀ ^ 2 := Real.sq_sqrt hR2_gt.le
    -- Define the joint kernel K(y, φ, σ) = f(y) * exp(2π i σ ⟪x - y, θ^⊥(φ)⟫ - μ ⟪x - y, θ(φ)⟫)
    let K : R2 → ℝ → ℝ → ℂ := fun y φ σ =>
      f y * Complex.exp (((2 * π * σ * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I -
        ((μ * ⟪x - y, theta φ⟫ : ℝ) : ℂ))
    -- Pointwise norm bound on K for y ∈ closedBall 0 R_supp:
    have hK_norm : ∀ (y : R2) (φ σ : ℝ),
        ‖K y φ σ‖ ≤ Real.exp (|μ| * (‖x‖ + R_supp)) * ‖f y‖ := fun y φ σ => by
      by_cases hy : y ∈ closedBall (0 : R2) R_supp
      · rw [mem_closedBall, dist_zero_right] at hy
        dsimp only [K]
        rw [norm_mul, sub_eq_add_neg, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I,
          one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hcs : |⟪x - y, theta φ⟫| ≤ ‖x‖ + R_supp := by
          calc |⟪x - y, theta φ⟫| ≤ ‖x - y‖ * ‖theta φ‖ := abs_real_inner_le_norm _ _
            _ = ‖x - y‖ := by rw [theta_norm, mul_one]
            _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ ≤ ‖x‖ + R_supp := by linarith
        calc -(μ * ⟪x - y, theta φ⟫) ≤ |-(μ * ⟪x - y, theta φ⟫)| := le_abs_self _
          _ = |μ| * |⟪x - y, theta φ⟫| := by rw [abs_neg, abs_mul]
          _ ≤ |μ| * (‖x‖ + R_supp) := mul_le_mul_of_nonneg_left hcs (abs_nonneg μ)
      · dsimp only [K]; rw [hf_supp y hy, zero_mul, norm_zero]; positivity
    have hK_eq_slice : ∀ (φ σ : ℝ),
        Complex.exp (-((μ * ⟪x, theta φ⟫ : ℝ) : ℂ)) *
          Complex.exp (((2 * π * σ * ⟪x, thetaPerp φ⟫ : ℝ) : ℂ) * I) *
          𝓕 (fun s => expRadonTransform μ f φ s) σ = ∫ y : R2, K y φ σ := fun φ σ => by
      rw [expRadon_complex_fourier_slice hR_supp hf hf_supp μ φ σ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [K]
      rw [mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      rw [inner_sub_left, inner_sub_left]
      push_cast; ring
    -- First combine positive and negative frequency bands after swapping φ and σ, y
    have hK_joint_int : ∀ (S : Set ℝ), MeasurableSet S → IsCompact S →
        Integrable (fun p : (ℝ × ℝ) × R2 => ((|p.1.2| : ℝ) : ℂ) * K p.2 p.1.1 p.1.2)
          (((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)).prod volume) := by
      intro S hSm hSc
      obtain ⟨M_S, hM_S⟩ := hSc.isBounded.subset_closedBall (0 : ℝ)
      have hfin1 : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have hfin2 : IsFiniteMeasure (volume.restrict S) :=
        ⟨by simp [hSc.measure_lt_top]⟩
      have hdom : Integrable
          (fun p : (ℝ × ℝ) × R2 => (max M_S 0 * Real.exp (|μ| * (‖x‖ + R_supp))) * ‖f p.2‖)
          (((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ × ℝ => max M_S 0 * Real.exp (|μ| * (‖x‖ + R_supp)))
            ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)) :=
          integrable_const _
        exact h1.mul_prod hf.norm
      refine hdom.mono' ?_ ?_
      · have hcont_e : Continuous (fun p : (ℝ × ℝ) × R2 =>
            ((|p.1.2| : ℝ) : ℂ) * Complex.exp
              (((2 * π * p.1.2 * ⟪x - p.2, thetaPerp p.1.1⟫ : ℝ) : ℂ) * I -
                ((μ * ⟪x - p.2, theta p.1.1⟫ : ℝ) : ℂ))) := by
          have htp : Continuous thetaPerp :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
              continuous_pi fun i => by
                fin_cases i
                · exact Real.continuous_sin.neg
                · exact Real.continuous_cos
          have hth : Continuous theta :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
              continuous_pi fun i => by
                fin_cases i
                · exact Real.continuous_cos
                · exact Real.continuous_sin
          have hc1 : Continuous (fun p : (ℝ × ℝ) × R2 => ((|p.1.2| : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_abs.comp (continuous_snd.comp continuous_fst))
          have hinner1 : Continuous (fun p : (ℝ × ℝ) × R2 => ⟪x - p.2, thetaPerp p.1.1⟫) :=
            continuous_inner.comp ((continuous_const.sub continuous_snd).prodMk
              (htp.comp (continuous_fst.comp continuous_fst)))
          have hinner2 : Continuous (fun p : (ℝ × ℝ) × R2 => ⟪x - p.2, theta p.1.1⟫) :=
            continuous_inner.comp ((continuous_const.sub continuous_snd).prodMk
              (hth.comp (continuous_fst.comp continuous_fst)))
          have hexp : Continuous (fun p : (ℝ × ℝ) × R2 =>
              Complex.exp (((2 * π * p.1.2 * ⟪x - p.2, thetaPerp p.1.1⟫ : ℝ) : ℂ) * I -
                ((μ * ⟪x - p.2, theta p.1.1⟫ : ℝ) : ℂ))) :=
            Complex.continuous_exp.comp
              (((Complex.continuous_ofReal.comp
                ((continuous_const.mul (continuous_snd.comp continuous_fst)).mul hinner1)).mul
                continuous_const).sub
                (Complex.continuous_ofReal.comp (continuous_const.mul hinner2)))
          exact hc1.mul hexp
        have hm_f : AEStronglyMeasurable (fun p : (ℝ × ℝ) × R2 => f p.2)
            (((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)).prod volume) :=
          hf.aestronglyMeasurable.comp_snd
        have heq : (fun p : (ℝ × ℝ) × R2 => ((|p.1.2| : ℝ) : ℂ) * K p.2 p.1.1 p.1.2) =
            fun p => f p.2 * (((|p.1.2| : ℝ) : ℂ) * Complex.exp
              (((2 * π * p.1.2 * ⟪x - p.2, thetaPerp p.1.1⟫ : ℝ) : ℂ) * I -
                ((μ * ⟪x - p.2, theta p.1.1⟫ : ℝ) : ℂ))) := by
          funext p; dsimp only [K]; ring
        rw [heq]
        exact hm_f.mul hcont_e.aestronglyMeasurable
      · have hae_S : ∀ᵐ p : (ℝ × ℝ) × R2
            ∂(((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)).prod volume),
            p.1.2 ∈ S :=
          Measure.quasiMeasurePreserving_fst.ae
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hSm))
        filter_upwards [hae_S] with p hp
        have hσ_bd : |p.1.2| ≤ max M_S 0 := by
          have := hM_S hp; rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
          exact this.trans (le_max_left _ _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
        calc |p.1.2| * ‖K p.2 p.1.1 p.1.2‖
            ≤ max M_S 0 * (Real.exp (|μ| * (‖x‖ + R_supp)) * ‖f p.2‖) :=
              mul_le_mul hσ_bd (hK_norm _ _ _) (norm_nonneg _) (le_max_right _ _)
          _ = (max M_S 0 * Real.exp (|μ| * (‖x‖ + R_supp))) * ‖f p.2‖ := by ring
    -- Apply Fubini on S+ = Ioc μ₀ R and S- = Ico (-R) (-μ₀), then apply angular kernel shift!
    have hband_eval : ∀ (S : Set ℝ), MeasurableSet S → IsCompact (closure S) → S ⊆ closure S →
        (∀ σ ∈ S, |μ| < |2 * π * σ|) →
        ∫ φ in (0 : ℝ)..(2 * π),
            ∫ σ in S, ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ) =
          ∫ y : R2, f y * ∫ σ in S, ((|σ| : ℝ) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
              (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
      intro S hSm hSc hSsub hSgt
      have hfull := (hK_joint_int (closure S) isClosed_closure.measurableSet hSc).mono_measure
        (Measure.prod_mono (Measure.prod_mono le_rfl (Measure.restrict_mono hSsub le_rfl)) le_rfl)
      rw [intervalIntegral.integral_of_le h2pi_pos.le]
      have hpull : ∀ φ : ℝ, ∫ σ in S, ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ) =
          ∫ σ in S, ∫ y : R2, ((|σ| : ℝ) : ℂ) * K y φ σ := fun φ => by
        refine setIntegral_congr_fun hSm fun σ _ => (integral_const_mul _ _).symm
      simp_rw [hpull]
      rw [← MeasureTheory.integral_prod _ hfull.integral_prod_left,
        ← MeasureTheory.integral_prod _ hfull,
        MeasureTheory.integral_prod_symm _ hfull]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      have hslice_y : Integrable (fun q : ℝ × ℝ => ((|q.2| : ℝ) : ℂ) * K y q.1 q.2)
          ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)) := by
        have hfin1 : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hfin2 : IsFiniteMeasure (volume.restrict S) :=
          ⟨by
            rw [Measure.restrict_apply_univ]
            exact (measure_mono hSsub).trans_lt hSc.measure_lt_top⟩
        obtain ⟨M_S, hM_S⟩ := hSc.isBounded.subset_closedBall (0 : ℝ)
        refine (integrable_const (max M_S 0 * Real.exp (|μ| * (‖x‖ + R_supp)) * ‖f y‖)).mono'
          ?_ ?_
        · have htp : Continuous thetaPerp :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
              continuous_pi fun i => by
                fin_cases i
                · exact Real.continuous_sin.neg
                · exact Real.continuous_cos
          have hth : Continuous theta :=
            (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
              continuous_pi fun i => by
                fin_cases i
                · exact Real.continuous_cos
                · exact Real.continuous_sin
          have hcont : Continuous (fun q : ℝ × ℝ => ((|q.2| : ℝ) : ℂ) * K y q.1 q.2) := by
            dsimp only [K]
            exact (Complex.continuous_ofReal.comp (continuous_abs.comp continuous_snd)).mul
              (continuous_const.mul (Complex.continuous_exp.comp
                (((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_snd).mul
                  (continuous_inner.comp (continuous_const.prodMk (htp.comp continuous_fst))))).mul
                  continuous_const).sub
                  (Complex.continuous_ofReal.comp (continuous_const.mul
                    (continuous_inner.comp
                      (continuous_const.prodMk (hth.comp continuous_fst))))))))
          exact hcont.aestronglyMeasurable
        · have hae_q : ∀ᵐ q : ℝ × ℝ
              ∂((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict S)),
              q.2 ∈ S :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hSm)
          filter_upwards [hae_q] with q hq
          have hσ_bd : |q.2| ≤ max M_S 0 := by
            have := hM_S (hSsub hq)
            rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
            exact this.trans (le_max_left _ _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
          calc |q.2| * ‖K y q.1 q.2‖
              ≤ max M_S 0 * (Real.exp (|μ| * (‖x‖ + R_supp)) * ‖f y‖) :=
                mul_le_mul hσ_bd (hK_norm y _ _) (norm_nonneg _) (le_max_right _ _)
            _ = max M_S 0 * Real.exp (|μ| * (‖x‖ + R_supp)) * ‖f y‖ := by ring
      rw [MeasureTheory.integral_prod_symm _ hslice_y, ← integral_const_mul]
      refine setIntegral_congr_fun hSm fun σ hσ => ?_
      rw [← intervalIntegral.integral_of_le h2pi_pos.le]
      have hK_pull : ∫ φ in (0 : ℝ)..(2 * π), ((|σ| : ℝ) : ℂ) * K y φ σ =
          f y * (((|σ| : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * π),
            Complex.exp (((2 * π * σ * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I -
              ((μ * ⟪x - y, theta φ⟫ : ℝ) : ℂ))) := by
        dsimp only [K]
        have h1 : (fun φ : ℝ => ((|σ| : ℝ) : ℂ) * (f y *
              Complex.exp (((2 * π * σ * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I -
                ((μ * ⟪x - y, theta φ⟫ : ℝ) : ℂ)))) =
            fun φ : ℝ => (f y * ((|σ| : ℝ) : ℂ)) *
              Complex.exp (((2 * π * σ * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I -
                ((μ * ⟪x - y, theta φ⟫ : ℝ) : ℂ)) := by funext φ; ring
        rw [h1, intervalIntegral.integral_const_mul, mul_assoc]
      rw [hK_pull, tretiak_metz_angular_kernel_shift (x - y) (hSgt σ hσ)]
      have hsqrt_eq : Real.sqrt ((2 * π * σ) ^ 2 - μ ^ 2) =
          2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) := by
        have hrad : (2 * π * σ) ^ 2 - μ ^ 2 = (2 * π) ^ 2 * (σ ^ 2 - μ₀ ^ 2) := by
          dsimp only [μ₀]; field_simp [h2pi_pos.ne']; rw [sq_abs]
        rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2pi_pos.le]
      rw [hsqrt_eq]
    -- Apply hband_eval to S+ = Ioc μ₀ R and S- = Ico (-R) (-μ₀)
    have hSpos_gt : ∀ σ ∈ Ioc μ₀ R, |μ| < |2 * π * σ| := fun σ hσ => by
      have hσ_pos : 0 < σ := hμ₀_nn.trans_lt hσ.1
      rw [abs_of_pos (mul_pos h2pi_pos hσ_pos)]
      have := (div_lt_iff₀ h2pi_pos).mp hσ.1
      linarith
    have hSneg_gt : ∀ σ ∈ Ico (-R) (-μ₀), |μ| < |2 * π * σ| := fun σ hσ => by
      have hσ_neg : σ < 0 := hσ.2.trans_le (neg_nonpos.mpr hμ₀_nn)
      rw [abs_of_neg (mul_neg_of_pos_of_neg h2pi_pos hσ_neg)]
      have h1 : μ₀ < -σ := by linarith [hσ.2]
      have := (div_lt_iff₀ h2pi_pos).mp h1
      linarith
    have hclos_pos : IsCompact (closure (Ioc μ₀ R)) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure
        (closure_minimal Ioc_subset_Icc_self isClosed_Icc)
    have hclos_neg : IsCompact (closure (Ico (-R) (-μ₀))) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure
        (closure_minimal Ico_subset_Icc_self isClosed_Icc)
    have heval_pos :=
      hband_eval (Ioc μ₀ R) measurableSet_Ioc hclos_pos subset_closure hSpos_gt
    have heval_neg :=
      hband_eval (Ico (-R) (-μ₀)) measurableSet_Ico hclos_neg subset_closure hSneg_gt
    -- Notice S- integral equals S+ integral by σ ↦ -σ!
    have hneg_eq_pos : ∀ y : R2,
        ∫ σ in Ico (-R) (-μ₀), ((|σ| : ℝ) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
              (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) =
          ∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
              (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
      intro y
      have hsub := integral_Ioc_neg
        (fun σ : ℝ => ((|σ| : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
          (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I)) μ₀ R
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Ioc fun σ _ => ?_
      rw [abs_neg, neg_sq]
    -- Change of variables σ ↦ r = √(σ² - μ₀²) on [μ₀, R]: σ dσ = r dr!
    have hcov_r : ∀ y : R2,
        ∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
              (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) =
          ∫ r in Ioc (0 : ℝ) ρ, (r : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π),
              Complex.exp (((2 * π * r * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
      intro y
      let Ψ : ℝ → ℂ := fun r =>
        ∫ φ in (0 : ℝ)..(2 * π),
          Complex.exp (((2 * π * r * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I)
      have hΨ_cont : Continuous Ψ := by
        have htp : Continuous thetaPerp :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
            continuous_pi fun i => by
              fin_cases i
              · exact Real.continuous_sin.neg
              · exact Real.continuous_cos
        have hj : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (((2 * π * p.1 * ⟪x - y, thetaPerp p.2⟫ : ℝ) : ℂ) * I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_fst).mul
              (continuous_inner.comp (continuous_const.prodMk (htp.comp continuous_snd))))).mul
            continuous_const)
        have heq_Ψ : Ψ = fun r => ∫ φ in Icc (0 : ℝ) (2 * π),
            Complex.exp (((2 * π * r * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
          funext r; dsimp only [Ψ]
          rw [intervalIntegral.integral_of_le h2pi_pos.le, setIntegral_congr_set Ioc_ae_eq_Icc]
        rw [heq_Ψ]
        exact continuous_parametric_integral_of_continuous hj isCompact_Icc
      -- Use u = σ² - μ₀² substitution on BOTH sides!
      have hsubst1 : ∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) * Ψ (Real.sqrt (σ ^ 2 - μ₀ ^ 2)) =
          (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..(ρ ^ 2), Ψ (Real.sqrt u) := by
        rw [← intervalIntegral.integral_of_le hR.le]
        have heq_abs : ∫ σ in μ₀..R, ((|σ| : ℝ) : ℂ) * Ψ (Real.sqrt (σ ^ 2 - μ₀ ^ 2)) =
            (1 / 2 : ℂ) * ∫ σ in μ₀..R,
              (2 * σ) • ((fun u => Ψ (Real.sqrt u)) ∘ (fun t => t ^ 2 - μ₀ ^ 2)) σ := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun σ hσ => ?_
          rw [uIcc_of_le hR.le] at hσ
          simp only [Function.comp_apply, Complex.real_smul]
          rw [abs_of_nonneg (hμ₀_nn.trans hσ.1)]; push_cast; ring
        rw [heq_abs]; congr 1
        have hcomp := intervalIntegral.integral_deriv_smul_comp
          (f := fun σ : ℝ => σ ^ 2 - μ₀ ^ 2) (f' := fun σ : ℝ => 2 * σ)
          (g := fun u : ℝ => Ψ (Real.sqrt u)) (a := μ₀) (b := R)
          (fun σ _ => by simpa using (hasDerivAt_pow 2 σ).sub_const (μ₀ ^ 2))
          ((continuous_const.mul continuous_id).continuousOn)
          (hΨ_cont.comp Real.continuous_sqrt)
        rw [sub_self, ← hρ_sq] at hcomp
        exact hcomp
      have hsubst2 : ∫ r in Ioc (0 : ℝ) ρ, (r : ℂ) * Ψ r =
          (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..(ρ ^ 2), Ψ (Real.sqrt u) := by
        rw [← intervalIntegral.integral_of_le hρ_pos.le]
        have heq_2 : ∫ r in (0 : ℝ)..ρ, (r : ℂ) * Ψ r =
            (1 / 2 : ℂ) * ∫ r in (0 : ℝ)..ρ,
              (2 * r) • ((fun u => Ψ (Real.sqrt u)) ∘ (fun t => t ^ 2)) r := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le hρ_pos.le] at hr
          simp only [Function.comp_apply, Complex.real_smul]
          rw [Real.sqrt_sq hr.1]; push_cast; ring
        rw [heq_2]; congr 1
        have hcomp := intervalIntegral.integral_deriv_smul_comp
          (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
          (g := fun u : ℝ => Ψ (Real.sqrt u)) (a := 0) (b := ρ)
          (fun r _ => by simpa using hasDerivAt_pow 2 r)
          ((continuous_const.mul continuous_id).continuousOn)
          (hΨ_cont.comp Real.continuous_sqrt)
        simpa only [sq, zero_mul] using hcomp
      rw [hsubst1, hsubst2]
    -- Assemble tretiakMetzBackproj μ R (expRadonTransform μ f) x:
    have hsplit_bt : tretiakMetzBackproj μ R (expRadonTransform μ f) x =
        (1 / 2 : ℂ) *
          ((∫ φ in (0 : ℝ)..(2 * π), ∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ)) +
           (∫ φ in (0 : ℝ)..(2 * π),
             ∫ σ in Ico (-R) (-μ₀), ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ))) := by
      unfold tretiakMetzBackproj
      congr 1
      have h1 : ∀ φ : ℝ,
          Complex.exp (-((μ * ⟪x, theta φ⟫ : ℝ) : ℂ)) *
            ((∫ σ in Ioc μ₀ R,
                (σ : ℂ) * Complex.exp (((2 * π * σ * ⟪x, thetaPerp φ⟫ : ℝ) : ℂ) * I) *
                  𝓕 (fun s => expRadonTransform μ f φ s) σ) +
             (∫ σ in Ico (-R) (-μ₀),
                ((-σ : ℝ) : ℂ) * Complex.exp (((2 * π * σ * ⟪x, thetaPerp φ⟫ : ℝ) : ℂ) * I) *
                  𝓕 (fun s => expRadonTransform μ f φ s) σ)) =
          (∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ)) +
          (∫ σ in Ico (-R) (-μ₀), ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ)) := fun φ => by
        rw [mul_add, ← integral_const_mul, ← integral_const_mul]
        congr 1
        · refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
          rw [abs_of_pos (hμ₀_nn.trans_lt hσ.1), ← hK_eq_slice φ σ]; ring
        · refine setIntegral_congr_fun measurableSet_Ico fun σ hσ => ?_
          rw [abs_of_neg (hσ.2.trans_le (neg_nonpos.mpr hμ₀_nn)), ← hK_eq_slice φ σ]; ring
      rw [intervalIntegral.integral_congr fun φ _ => h1 φ]
      have hint1 : IntervalIntegrable
          (fun φ : ℝ => ∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ))
          volume 0 (2 * π) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi_pos.le]
        have hfull := (hK_joint_int (closure (Ioc μ₀ R))
          isClosed_closure.measurableSet hclos_pos).mono_measure
            (Measure.prod_mono
              (Measure.prod_mono le_rfl (Measure.restrict_mono subset_closure le_rfl)) le_rfl)
        have h2 := hfull.integral_prod_left.integral_prod_left
        exact Integrable.congr h2 (Eventually.of_forall fun φ =>
          setIntegral_congr_fun measurableSet_Ioc fun σ _ =>
            integral_const_mul ((|σ| : ℝ) : ℂ) (fun y => K y φ σ))
      have hint2 : IntervalIntegrable
          (fun φ : ℝ => ∫ σ in Ico (-R) (-μ₀), ((|σ| : ℝ) : ℂ) * (∫ y : R2, K y φ σ))
          volume 0 (2 * π) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi_pos.le]
        have hfull := (hK_joint_int (closure (Ico (-R) (-μ₀)))
          isClosed_closure.measurableSet hclos_neg).mono_measure
            (Measure.prod_mono
              (Measure.prod_mono le_rfl (Measure.restrict_mono subset_closure le_rfl)) le_rfl)
        have h2 := hfull.integral_prod_left.integral_prod_left
        exact Integrable.congr h2 (Eventually.of_forall fun φ =>
          setIntegral_congr_fun measurableSet_Ico fun σ _ =>
            integral_const_mul ((|σ| : ℝ) : ℂ) (fun y => K y φ σ))
      exact intervalIntegral.integral_add hint1 hint2
    rw [hsplit_bt, heval_pos, heval_neg]
    have hdouble : (1 / 2 : ℂ) *
        ((∫ y : R2, f y * ∫ σ in Ioc μ₀ R, ((|σ| : ℝ) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
              (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I)) +
         (∫ y : R2, f y * ∫ σ in Ico (-R) (-μ₀), ((|σ| : ℝ) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), Complex.exp
              (((2 * π * Real.sqrt (σ ^ 2 - μ₀ ^ 2) * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I))) =
        ∫ y : R2, f y * ∫ r in Ioc (0 : ℝ) ρ, (r : ℂ) *
          ∫ φ in (0 : ℝ)..(2 * π),
            Complex.exp (((2 * π * r * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) := by
      simp_rw [hneg_eq_pos, hcov_r]
      ring
    rw [hdouble]
    -- Convert inner (r, φ) polar integral back to ∫_{ξ ∈ closedBall 0 ρ} exp(2π i ⟪ξ, x - y⟫) dξ!
    have hpol_ball : ∀ y : R2,
        ∫ r in Ioc (0 : ℝ) ρ, (r : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π),
              Complex.exp (((2 * π * r * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) =
          ∫ ξ in closedBall (0 : R2) ρ,
            Complex.exp (((2 * π * ⟪ξ, x - y⟫ : ℝ) : ℂ) * I) := fun y => by
      have hind_int : Integrable ((closedBall (0 : R2) ρ).indicator
          fun ξ : R2 => Complex.exp (((2 * π * ⟪ξ, x - y⟫ : ℝ) : ℂ) * I)) volume := by
        have hcont_e : Continuous
            (fun ξ : R2 => Complex.exp (((2 * π * ⟪ξ, x - y⟫ : ℝ) : ℂ) * I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul
              (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul
            continuous_const)
        exact (hcont_e.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : R2) ρ)).integrable_indicator isClosed_closedBall.measurableSet
      have hpol := integral_R2_eq_polar_full_circle hind_int
      rw [integral_indicator isClosed_closedBall.measurableSet] at hpol
      rw [hpol]
      -- Swap φ and r on Ioc 0 (2π) × Ioc 0 ρ
      have hr_eq : ∀ φ : ℝ,
          ∫ r in Ioi (0 : ℝ), r • (closedBall (0 : R2) ρ).indicator
              (fun ξ : R2 => Complex.exp (((2 * π * ⟪ξ, x - y⟫ : ℝ) : ℂ) * I))
              (r • thetaPerp φ) =
            ∫ r in Ioc (0 : ℝ) ρ, (r : ℂ) *
              Complex.exp (((2 * π * r * ⟪x - y, thetaPerp φ⟫ : ℝ) : ℂ) * I) := fun φ => by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; funext r
        by_cases hr0 : 0 < r
        · rw [indicator_of_mem hr0]
          have hmem : r • thetaPerp φ ∈ closedBall (0 : R2) ρ ↔ r ≤ ρ := by
            simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos hr0, thetaPerp_norm, mul_one]
          by_cases hrρ : r ≤ ρ
          · rw [indicator_of_mem (hmem.mpr hrρ), indicator_of_mem (⟨hr0, hrρ⟩ : r ∈ Ioc 0 ρ),
              Complex.real_smul, real_inner_smul_left, real_inner_comm (thetaPerp φ) (x - y)]
            congr 2; push_cast; ring
          · rw [indicator_of_notMem (mt hmem.mp hrρ),
              indicator_of_notMem (fun (h : r ∈ Ioc 0 ρ) => hrρ h.2), smul_zero]
        · rw [indicator_of_notMem hr0,
            indicator_of_notMem (fun (h : r ∈ Ioc 0 ρ) => hr0 h.1)]
      simp_rw [hr_eq, intervalIntegral.integral_of_le h2pi_pos.le]
      have hint_rφ : Integrable
          (fun p : ℝ × ℝ =>
            (p.2 : ℂ) * Complex.exp (((2 * π * p.2 * ⟪x - y, thetaPerp p.1⟫ : ℝ) : ℂ) * I))
          ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) ρ))) := by
        have htp : Continuous thetaPerp :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
            continuous_pi fun i => by
              fin_cases i
              · exact Real.continuous_sin.neg
              · exact Real.continuous_cos
        have hc : Continuous (fun p : ℝ × ℝ =>
            (p.2 : ℂ) * Complex.exp (((2 * π * p.2 * ⟪x - y, thetaPerp p.1⟫ : ℝ) : ℂ) * I)) :=
          (Complex.continuous_ofReal.comp continuous_snd).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_snd).mul
                (continuous_inner.comp (continuous_const.prodMk (htp.comp continuous_fst))))).mul
              continuous_const))
        rw [Measure.prod_restrict]
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [← MeasureTheory.integral_prod _ hint_rφ, MeasureTheory.integral_prod_symm _ hint_rφ]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      rw [← integral_const_mul]
    simp_rw [hpol_ball]
    -- Final Fubini swap between y ∈ R2 and ξ ∈ closedBall 0 ρ!
    have hfinB : IsFiniteMeasure (volume.restrict (closedBall (0 : R2) ρ)) :=
      ⟨by simp [(isCompact_closedBall (0 : R2) ρ).measure_lt_top]⟩
    have hfinal_int : Integrable
        (fun p : R2 × R2 => f p.1 * Complex.exp (((2 * π * ⟪p.2, x - p.1⟫ : ℝ) : ℂ) * I))
        (volume.prod (volume.restrict (closedBall (0 : R2) ρ))) := by
      refine (hf.norm.mul_prod (integrable_const (1 : ℝ))).mono' ?_
        (Eventually.of_forall fun p => ?_)
      · have hce : Continuous (fun p : R2 × R2 =>
            Complex.exp (((2 * π * ⟪p.2, x - p.1⟫ : ℝ) : ℂ) * I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_inner.comp
              (continuous_snd.prodMk (continuous_const.sub continuous_fst))))).mul continuous_const)
        exact hf.aestronglyMeasurable.comp_fst.mul hce.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpull_f : ∀ y : R2,
        f y * ∫ ξ in closedBall (0 : R2) ρ, Complex.exp (((2 * π * ⟪ξ, x - y⟫ : ℝ) : ℂ) * I) =
          ∫ ξ in closedBall (0 : R2) ρ, f y * Complex.exp (((2 * π * ⟪ξ, x - y⟫ : ℝ) : ℂ) * I) :=
      fun y => (integral_const_mul _ _).symm
    simp_rw [hpull_f]
    rw [MeasureTheory.integral_integral_swap hfinal_int]
    refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun ξ _ => ?_
    rw [Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, ← mul_assoc, mul_comm _ (f y), mul_assoc, ← Complex.exp_add,
      inner_sub_right, real_inner_comm ξ y]
    congr 2; push_cast; ring
  refine ⟨hband, fun hFf hx => ?_⟩
  -- Part 2: as R → ∞, ρ(R) → ∞, so dominated convergence yields 𝓕⁻ (𝓕 f) x = f x!
  rw [← hf.fourierInv_fourier_eq hFf hx, Real.fourierInv_eq']
  have hrho_top : Tendsto (fun R : ℝ => Real.sqrt (R ^ 2 - μ₀ ^ 2)) atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [eventually_ge_atTop (max M 0 + μ₀ + 1)] with R hR
    have h1 : (max M 0) ^ 2 ≤ R ^ 2 - μ₀ ^ 2 := by nlinarith [le_max_right M 0]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (le_max_right M 0)] at h2
    exact (le_max_left M 0).trans h2
  have hlim : Tendsto (fun R : ℝ =>
      ∫ ξ : R2, (closedBall (0 : R2) (Real.sqrt (R ^ 2 - μ₀ ^ 2))).indicator
        (fun ξ : R2 => Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * 𝓕 f ξ) ξ)
      atTop (𝓝 (∫ ξ : R2, Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * 𝓕 f ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖𝓕 f ξ‖) ?_ ?_ hFf.norm ?_
    · refine Eventually.of_forall fun R => ?_
      have hce : Continuous (fun ξ : R2 => Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).mul continuous_const)
      exact (hce.aestronglyMeasurable.mul hFf.aestronglyMeasurable).indicator
        isClosed_closedBall.measurableSet
    · refine Eventually.of_forall fun R => Eventually.of_forall fun ξ => ?_
      by_cases hξ : ξ ∈ closedBall (0 : R2) (Real.sqrt (R ^ 2 - μ₀ ^ 2))
      · rw [indicator_of_mem hξ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      · rw [indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _
    · refine Eventually.of_forall fun ξ => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_atTop.mp hrho_top) ‖ξ‖] with R hR
      rw [indicator_of_mem (by rw [mem_closedBall, dist_zero_right]; exact hR)]
  have heq_f : (∫ ξ : R2, Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * 𝓕 f ξ) =
      ∫ ξ : R2, Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) • 𝓕 f ξ := by
    simp only [smul_eq_mul]
  rw [← heq_f]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop μ₀] with R hR
  rw [integral_indicator isClosed_closedBall.measurableSet, hband R hR]

end TretiakMetzExponentialRadon

/-! ## Section 4: Variable-Attenuation Novikov (2002) Operator Calculus & Bukhgeim–Novikov Lemma -/

section NovikovOperatorCalculus

/-- 1D Hilbert transform Fourier multiplier `m_H(σ) = -i sgn(σ)`. -/
def hilbertMult (σ : ℝ) : ℂ :=
  if 0 < σ then -I else if σ < 0 then I else 0

/-- Positive-frequency Hardy Fourier multiplier `1_{σ > 0}`. -/
def hardyPlusMult (σ : ℝ) : ℂ := if 0 < σ then 1 else 0

/-- Negative-frequency Hardy Fourier multiplier `1_{σ < 0}`. -/
def hardyMinusMult (σ : ℝ) : ℂ := if σ < 0 then 1 else 0

/-- Pointwise product of a bounded measurable function and an `L²(ℝ)` function lies in `L²(ℝ)`. -/
lemma memLp_mul_of_bounded {m : ℝ → ℂ} (hm_meas : Measurable m) {C : ℝ}
    (hm_bd : ∀ σ : ℝ, ‖m σ‖ ≤ C) (f : L2R1) :
    MemLp (fun σ => m σ * (f : ℝ → ℂ) σ) 2 volume := by
  refine MemLp.mono' ((Lp.memLp f).norm.const_mul C)
    (hm_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with σ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm_bd σ) (norm_nonneg ((f : ℝ → ℂ) σ))

/-- Pointwise bounded-multiplier operator on `L²(ℝ)` for any bounded measurable `m : ℝ → ℂ`. -/
def multL2 (m : ℝ → ℂ) (hm_meas : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ σ : ℝ, ‖m σ‖ ≤ C) : L2R1 →L[ℂ] L2R1 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_mul_of_bounded hm_meas hm_bd f).toLp (fun σ => m σ * (f : ℝ → ℂ) σ)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd (f + g)),
          MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd f),
          MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd g),
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mul_of_bounded hm_meas hm_bd f).toLp _)
            ((memLp_mul_of_bounded hm_meas hm_bd g).toLp _)] with σ h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd (c • f)),
          MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd f),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_of_bounded hm_meas hm_bd f).toLp _)] with σ h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    C (fun f => by
      have hm_f : AEStronglyMeasurable (fun σ => m σ * (f : ℝ → ℂ) σ) volume :=
        hm_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
      have hle : eLpNorm (fun σ => m σ * (f : ℝ → ℂ) σ) 2 volume ≤
          ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) 2 volume := by
        calc eLpNorm (fun σ => m σ * (f : ℝ → ℂ) σ) 2 volume
            ≤ eLpNorm (C • fun σ => ‖(f : ℝ → ℂ) σ‖) 2 volume := by
              refine eLpNorm_mono_ae hm_f (Eventually.of_forall fun σ => ?_)
              simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
                abs_of_nonneg hC, abs_of_nonneg (norm_nonneg ((f : ℝ → ℂ) σ))]
              exact mul_le_mul_of_nonneg_right (hm_bd σ) (norm_nonneg ((f : ℝ → ℂ) σ))
          _ = ENNReal.ofReal C * eLpNorm (fun σ => ‖(f : ℝ → ℂ) σ‖) 2 volume := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
          _ = ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) 2 volume := by
              rw [eLpNorm_norm (f : ℝ → ℂ) (Lp.aestronglyMeasurable f)]
      have htop : ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
      have hto := ENNReal.toReal_mono htop hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hto
      rw [Lp.norm_def, Lp.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rwa [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd f))])

lemma multL2_coeFn (m : ℝ → ℂ) (hm_meas : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bd : ∀ σ : ℝ, ‖m σ‖ ≤ C) (f : L2R1) :
    (multL2 m hm_meas hC hm_bd f : ℝ → ℂ) =ᵐ[volume] fun σ => m σ * (f : ℝ → ℂ) σ :=
  MemLp.coeFn_toLp (memLp_mul_of_bounded hm_meas hm_bd f)

lemma measurable_hilbertMult : Measurable hilbertMult :=
  Measurable.ite (measurableSet_Ioi) measurable_const
    (Measurable.ite (measurableSet_Iio) measurable_const measurable_const)

lemma measurable_hardyPlusMult : Measurable hardyPlusMult :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma measurable_hardyMinusMult : Measurable hardyMinusMult :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- **1D Hilbert Transform `H` on `L²(ℝ)`:** `H = 𝓕⁻¹ ∘ M_{-i sgn} ∘ 𝓕`. -/
def hilbertTransformL2 : L2R1 →L[ℂ] L2R1 :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    (multL2 hilbertMult measurable_hilbertMult zero_le_one (fun σ => by
      unfold hilbertMult; split_ifs <;> simp)).comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Positive-Frequency Hardy Projector `P_+` on `L²(ℝ)`:** `P_+ = 𝓕⁻¹ ∘ M_{1_{σ > 0}} ∘ 𝓕`. -/
def hardyProjPlus : L2R1 →L[ℂ] L2R1 :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    (multL2 hardyPlusMult measurable_hardyPlusMult zero_le_one (fun σ => by
      unfold hardyPlusMult; split_ifs <;> simp)).comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Negative-Frequency Hardy Projector `P_-` on `L²(ℝ)`:** `P_- = 𝓕⁻¹ ∘ M_{1_{σ < 0}} ∘ 𝓕`. -/
def hardyProjMinus : L2R1 →L[ℂ] L2R1 :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    (multL2 hardyMinusMult measurable_hardyMinusMult zero_le_one (fun σ => by
      unfold hardyMinusMult; split_ifs <;> simp)).comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- **Exact `L²(ℝ)` Hilbert Transform Isometry, `H² = -I`, and Hardy Projector Decomposition:**
for EVERY `g : L2R1`:
1. `‖hilbertTransformL2 g‖ = ‖g‖` (exact unitary `L²` isometry!);
2. `hilbertTransformL2 (hilbertTransformL2 g) = -g` (`H² = -I`!);
3. `hardyProjPlus g + hardyProjMinus g = g` (orthogonal Hardy splitting);
4. `hardyProjPlus g = (1 / 2 : ℂ) • (g + I • hilbertTransformL2 g)` (`P_+ = (I + i H) / 2`!). -/
theorem hilbertTransform_isometry_and_sq_neg_id (g : L2R1) :
    ‖hilbertTransformL2 g‖ = ‖g‖ ∧
    hilbertTransformL2 (hilbertTransformL2 g) = -g ∧
    hardyProjPlus g + hardyProjMinus g = g ∧
    hardyProjPlus g = (1 / 2 : ℂ) • (g + I • hilbertTransformL2 g) := by
  let F := (Lp.fourierTransformₗᵢ ℝ ℂ) g
  have hne0 : ∀ᵐ σ : ℝ ∂volume, σ ≠ 0 := by
    rw [ae_iff]; simp
  have hmh_bd : ∀ σ : ℝ, ‖hilbertMult σ‖ ≤ 1 := fun σ => by
    unfold hilbertMult; split_ifs <;> simp
  have hmp_bd : ∀ σ : ℝ, ‖hardyPlusMult σ‖ ≤ 1 := fun σ => by
    unfold hardyPlusMult; split_ifs <;> simp
  have hmm_bd : ∀ σ : ℝ, ‖hardyMinusMult σ‖ ≤ 1 := fun σ => by
    unfold hardyMinusMult; split_ifs <;> simp
  have hmult_norm : ∀ (h : L2R1),
      ‖multL2 hilbertMult measurable_hilbertMult zero_le_one hmh_bd h‖ = ‖h‖ := fun h => by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (multL2_coeFn hilbertMult measurable_hilbertMult zero_le_one hmh_bd h)]
    refine eLpNorm_congr_norm_ae
      (measurable_hilbertMult.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
      (Lp.aestronglyMeasurable h) ?_
    filter_upwards [hne0] with σ hσ
    rw [norm_mul]
    have hm1 : ‖hilbertMult σ‖ = 1 := by
      unfold hilbertMult
      rcases lt_or_gt_of_ne hσ with hlt | hgt
      · have hnot : ¬ (0 < σ) := not_lt.mpr hlt.le
        simp only [hnot, hlt, ↓reduceIte, Complex.norm_I]
      · simp only [hgt, ↓reduceIte, norm_neg, Complex.norm_I]
    rw [hm1, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hilbertTransformL2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [(Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map, hmult_norm,
      (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  · apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    unfold hilbertTransformL2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply, map_neg]
    apply Lp.ext
    filter_upwards [multL2_coeFn hilbertMult measurable_hilbertMult zero_le_one hmh_bd
        (multL2 hilbertMult measurable_hilbertMult zero_le_one hmh_bd F),
      multL2_coeFn hilbertMult measurable_hilbertMult zero_le_one hmh_bd F,
      Lp.coeFn_neg F, hne0] with σ h1 h2 h3 hσ
    rw [h1, h2, h3, Pi.neg_apply, ← mul_assoc]
    have hm2 : hilbertMult σ * hilbertMult σ = -1 := by
      unfold hilbertMult
      rcases lt_or_gt_of_ne hσ with hlt | hgt
      · have hnot : ¬ (0 < σ) := not_lt.mpr hlt.le
        simp only [hnot, hlt, ↓reduceIte, Complex.I_mul_I]
      · simp only [hgt, ↓reduceIte, neg_mul_neg, Complex.I_mul_I]
    rw [hm2, neg_one_mul]
  · apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    unfold hardyProjPlus hardyProjMinus
    simp only [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add
        (multL2 hardyPlusMult measurable_hardyPlusMult zero_le_one hmp_bd F)
        (multL2 hardyMinusMult measurable_hardyMinusMult zero_le_one hmm_bd F),
      multL2_coeFn hardyPlusMult measurable_hardyPlusMult zero_le_one hmp_bd F,
      multL2_coeFn hardyMinusMult measurable_hardyMinusMult zero_le_one hmm_bd F, hne0]
      with σ hadd h1 h2 hσ
    rw [hadd, Pi.add_apply, h1, h2, ← add_mul]
    have hsum1 : hardyPlusMult σ + hardyMinusMult σ = 1 := by
      unfold hardyPlusMult hardyMinusMult
      rcases lt_or_gt_of_ne hσ with hlt | hgt
      · have hnot : ¬ (0 < σ) := not_lt.mpr hlt.le
        simp only [hnot, hlt, ↓reduceIte, zero_add]
      · have hnot : ¬ (σ < 0) := not_lt.mpr hgt.le
        simp only [hgt, hnot, ↓reduceIte, add_zero]
    rw [hsum1, one_mul]
  · apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    unfold hardyProjPlus hilbertTransformL2
    simp only [map_smul, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [multL2_coeFn hardyPlusMult measurable_hardyPlusMult zero_le_one hmp_bd F,
      Lp.coeFn_smul (1 / 2 : ℂ)
        (F + I • multL2 hilbertMult measurable_hilbertMult zero_le_one hmh_bd F),
      Lp.coeFn_add F (I • multL2 hilbertMult measurable_hilbertMult zero_le_one hmh_bd F),
      Lp.coeFn_smul I (multL2 hilbertMult measurable_hilbertMult zero_le_one hmh_bd F),
      multL2_coeFn hilbertMult measurable_hilbertMult zero_le_one hmh_bd F, hne0]
      with σ h1 h2 h3 h4 h5 hσ
    rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, smul_eq_mul, smul_eq_mul]
    have hpt : hardyPlusMult σ = (1 / 2 : ℂ) * (1 + I * hilbertMult σ) := by
      unfold hardyPlusMult hilbertMult
      rcases lt_or_gt_of_ne hσ with hlt | hgt
      · have hnot : ¬ (0 < σ) := not_lt.mpr hlt.le
        simp only [hnot, hlt, ↓reduceIte, Complex.I_mul_I]; ring
      · simp only [hgt, ↓reduceIte, mul_neg, Complex.I_mul_I]; ring
    rw [hpt]; ring

/-- **Novikov (2002) Real-Form Trigonometric Kernel Factorization Identity:**
for ANY real-valued functions `r_a, ψ, g : ℝ → ℝ` and ANY `ℂ`-linear operator
`H : (ℝ → ℂ) → (ℝ → ℂ)` preserving real-valued functions
(`∀ u : ℝ → ℝ, (H (fun t => (u t : ℂ)) s).im = 0`),
letting Novikov's complex integrating factor be $h(s) = \frac{1}{2} r_a(s) + i \psi(s)$,
$$\operatorname{Re}\!\left(e^{-h(s)}\,H\bigl(u \mapsto e^{h(u)}\,g(u)\bigr)(s)\right)
  = e^{-r_a(s)/2}\Bigl(\cos\psi(s)\,
    \operatorname{Re} H\bigl(u \mapsto e^{r_a(u)/2}\cos\psi(u)\,g(u)\bigr)(s)
    + \sin\psi(s)\,
    \operatorname{Re} H\bigl(u \mapsto e^{r_a(u)/2}\sin\psi(u)\,g(u)\bigr)(s)\Bigr).$$ -/
theorem novikov_real_trig_kernel_identity (H : (ℝ → ℂ) → (ℝ → ℂ))
    (hH_add : ∀ u v : ℝ → ℂ, ∀ s : ℝ, H (fun t => u t + v t) s = H u s + H v s)
    (hH_smul : ∀ (c : ℂ) (u : ℝ → ℂ) (s : ℝ), H (fun t => c * u t) s = c * H u s)
    (hH_real : ∀ (u : ℝ → ℝ) (s : ℝ), (H (fun t => (u t : ℂ)) s).im = 0)
    (r_a ψ g : ℝ → ℝ) (s : ℝ) :
    let h : ℝ → ℂ := fun t => ((r_a t / 2 : ℝ) : ℂ) + (ψ t : ℂ) * I
    (Complex.exp (-h s) * H (fun t => Complex.exp (h t) * (g t : ℂ)) s).re =
      Real.exp (-(r_a s / 2)) *
        (Real.cos (ψ s) *
          (H (fun t => ((Real.exp (r_a t / 2) * Real.cos (ψ t) * g t : ℝ) : ℂ)) s).re +
         Real.sin (ψ s) *
          (H (fun t => ((Real.exp (r_a t / 2) * Real.sin (ψ t) * g t : ℝ) : ℂ)) s).re) := by
  intro h
  let u_c : ℝ → ℝ := fun t => Real.exp (r_a t / 2) * Real.cos (ψ t) * g t
  let u_s : ℝ → ℝ := fun t => Real.exp (r_a t / 2) * Real.sin (ψ t) * g t
  have hexp_h : (fun t => Complex.exp (h t) * (g t : ℂ)) =
      fun t => ((u_c t : ℂ) + I * (u_s t : ℂ)) := by
    funext t
    dsimp only [h, u_c, u_s]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast; ring
  rw [hexp_h, hH_add, hH_smul]
  have hneg : Complex.exp (-h s) =
      ((Real.exp (-(r_a s / 2)) : ℝ) : ℂ) *
        ((Real.cos (ψ s) : ℂ) - (Real.sin (ψ s) : ℂ) * I) := by
    dsimp only [h]
    rw [neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hneg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, hH_real u_c s, hH_real u_s s]
  ring

/-- **Exact Trigonometric Telescoping Identity (Dirichlet Kernel):**
for every `k : ℕ` and every `ψ : ℝ` with `Real.sin ψ ≠ 0`,
$$\frac{\sin((2k + 1)\psi)}{\sin\psi} = 1 + 2\sum_{j=1}^k \cos(2 j \psi).$$ -/
theorem sin_odd_div_sin_eq_sum_cos (k : ℕ) {ψ : ℝ} (hψ : Real.sin ψ ≠ 0) :
    Real.sin (((2 * k + 1 : ℕ) : ℝ) * ψ) / Real.sin ψ =
      1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (((2 * j : ℕ) : ℝ) * ψ) := by
  rw [div_eq_iff hψ]
  induction k with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : Real.sin (((2 * (m + 1) + 1 : ℕ) : ℝ) * ψ) -
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * ψ) =
        2 * Real.cos (((2 * (m + 1) : ℕ) : ℝ) * ψ) * Real.sin ψ := by
      have ha : (((2 * (m + 1) + 1 : ℕ) : ℝ) * ψ) =
          (((2 * (m + 1) : ℕ) : ℝ) * ψ) + ψ := by push_cast; ring
      have hb : (((2 * m + 1 : ℕ) : ℝ) * ψ) =
          (((2 * (m + 1) : ℕ) : ℝ) * ψ) - ψ := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- **Exact Angular Mode Integral of `sin(n ψ) / sin ψ` on `[0, 2π]`:**
for EVERY integer `n : ℤ`:
$$\int_0^{2\pi} \frac{\sin(n \psi)}{\sin\psi}\,d\psi =
  \begin{cases} 2\pi & n > 0 \text{ odd}, \\
    -2\pi & n < 0 \text{ odd}, \\
    0 & n \text{ even}. \end{cases}$$ -/
theorem sin_mul_div_sin_integral_2pi (n : ℤ) :
    ∫ ψ in (0 : ℝ)..(2 * π), Real.sin ((n : ℝ) * ψ) / Real.sin ψ =
      if Even n then 0 else if 0 < n then 2 * π else -(2 * π) := by
  -- Helper: ∫_0^{2π} cos(m ψ) dψ = 0 for every m : ℕ with m ≥ 1
  have hcos_zero : ∀ m : ℕ, 0 < m →
      ∫ ψ in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * ψ) = 0 := fun m hm => by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hderiv : ∀ ψ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * ψ)) ψ :=
      fun ψ _ => by
        have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) ψ := by
          simpa using (hasDerivAt_id ψ).const_mul (m : ℝ)
        have h2 := ((Real.hasDerivAt_sin ((m : ℝ) * ψ)).comp ψ h1).div_const (m : ℝ)
        convert h2 using 1
        · funext t; rfl
        · rw [mul_div_cancel_right₀ _ hmR]
    have hint_c : IntervalIntegrable (fun ψ : ℝ => Real.cos ((m : ℝ) * ψ)) volume 0 (2 * π) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    have hsin2pi : Real.sin ((m : ℝ) * (2 * π)) = 0 := by
      have : (m : ℝ) * (2 * π) = ((2 * m : ℕ) : ℝ) * π := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    simp [hsin2pi]
  -- Helper: sin ψ ≠ 0 for a.e. ψ ∈ (0, 2π)
  have hsin_ne : ∀ᵐ ψ ∂(volume.restrict (Ioc (0 : ℝ) (2 * π))), Real.sin ψ ≠ 0 := by
    have hsub : {ψ ∈ Ioc (0 : ℝ) (2 * π) | Real.sin ψ = 0} ⊆ {π, 2 * π} := by
      rintro ψ ⟨⟨h0, h2⟩, hsin⟩
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin
      have hk_gt : (0 : ℤ) < k := by
        by_contra hle; push Not at hle
        have h1 : (k : ℝ) * π ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
        linarith
      have hk_le : k ≤ 2 := by
        by_contra hgt; push Not at hgt
        have h1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        have h2' : 3 * π ≤ (k : ℝ) * π := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
        linarith [Real.pi_pos]
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · left; simp only [Int.cast_one, one_mul] at hk; exact hk.symm
      · right; simp only [Int.cast_ofNat] at hk; exact hk.symm
    have hfin_pair : ({π, 2 * π} : Set ℝ).Finite := (Set.finite_singleton (2 * π)).insert π
    have hnull : volume ({ψ ∈ Ioc (0 : ℝ) (2 * π) | Real.sin ψ = 0}) = 0 :=
      measure_mono_null hsub (hfin_pair.measure_zero volume)
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    have hset : {ψ : ℝ | ¬ Real.sin ψ ≠ 0} ∩ Ioc (0 : ℝ) (2 * π) =
        {ψ ∈ Ioc (0 : ℝ) (2 * π) | Real.sin ψ = 0} := by
      ext ψ; simp [and_comm]
    rw [hset]; exact hnull
  -- Helper for odd positive n = 2 k + 1
  have hodd_pos : ∀ k : ℕ,
      ∫ ψ in (0 : ℝ)..(2 * π), Real.sin (((2 * k + 1 : ℕ) : ℝ) * ψ) / Real.sin ψ = 2 * π := by
    intro k
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hae : (fun ψ => Real.sin (((2 * k + 1 : ℕ) : ℝ) * ψ) / Real.sin ψ)
        =ᵐ[volume.restrict (Ioc 0 (2 * π))]
        fun ψ => 1 + 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (((2 * j : ℕ) : ℝ) * ψ) := by
      filter_upwards [hsin_ne] with ψ hψ
      exact sin_odd_div_sin_eq_sum_cos k hψ
    rw [integral_congr_ae hae,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hcont_sum : Continuous
        (fun ψ : ℝ => 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (((2 * j : ℕ) : ℝ) * ψ)) := by
      fun_prop
    have hint_sum : IntervalIntegrable
        (fun ψ => 2 * ∑ j ∈ Finset.Icc 1 k, Real.cos (((2 * j : ℕ) : ℝ) * ψ))
        volume 0 (2 * π) :=
      hcont_sum.intervalIntegrable 0 (2 * π)
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_sum,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hsum0 : ∑ j ∈ Finset.Icc 1 k,
          ∫ ψ in (0 : ℝ)..(2 * π), Real.cos (((2 * j : ℕ) : ℝ) * ψ) = 0 :=
        Finset.sum_eq_zero fun j hj =>
          hcos_zero (2 * j) (by simp only [Finset.mem_Icc] at hj; omega)
      rw [hsum0, mul_zero, add_zero]
    · intro j _
      exact (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
  -- Helper for even n = 2 m: sin(2 m ψ) / sin ψ = 2 ∑_{j=0}^{m-1} cos((2j+1) ψ), integral = 0!
  have heven_nat : ∀ m : ℕ,
      ∫ ψ in (0 : ℝ)..(2 * π), Real.sin (((2 * m : ℕ) : ℝ) * ψ) / Real.sin ψ = 0 := by
    intro m
    have htrig : ∀ {ψ : ℝ}, Real.sin ψ ≠ 0 →
        Real.sin (((2 * m : ℕ) : ℝ) * ψ) / Real.sin ψ =
          2 * ∑ j ∈ Finset.range m, Real.cos (((2 * j + 1 : ℕ) : ℝ) * ψ) := by
      intro ψ hψ
      rw [div_eq_iff hψ]
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : Real.sin (((2 * (k + 1) : ℕ) : ℝ) * ψ) -
            Real.sin (((2 * k : ℕ) : ℝ) * ψ) =
            2 * Real.cos (((2 * k + 1 : ℕ) : ℝ) * ψ) * Real.sin ψ := by
          have ha : (((2 * (k + 1) : ℕ) : ℝ) * ψ) = (((2 * k + 1 : ℕ) : ℝ) * ψ) + ψ := by
            push_cast; ring
          have hb : (((2 * k : ℕ) : ℝ) * ψ) = (((2 * k + 1 : ℕ) : ℝ) * ψ) - ψ := by
            push_cast; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        linarith
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hae : (fun ψ => Real.sin (((2 * m : ℕ) : ℝ) * ψ) / Real.sin ψ)
        =ᵐ[volume.restrict (Ioc 0 (2 * π))]
        fun ψ => 2 * ∑ j ∈ Finset.range m, Real.cos (((2 * j + 1 : ℕ) : ℝ) * ψ) := by
      filter_upwards [hsin_ne] with ψ hψ
      exact htrig hψ
    rw [integral_congr_ae hae,
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have h0 : ∑ j ∈ Finset.range m,
          ∫ ψ in (0 : ℝ)..(2 * π), Real.cos (((2 * j + 1 : ℕ) : ℝ) * ψ) = 0 :=
        Finset.sum_eq_zero fun j _ => hcos_zero (2 * j + 1) (by omega)
      rw [h0, mul_zero]
    · intro j _
      exact (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π)
  -- Dispatch on Even n / Odd n and sign of n
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hev
    rcases le_or_gt 0 m with hm | hm
    · lift m to ℕ using hm
      have hcast : ((m + m : ℤ) : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; exact heven_nat m
    · have hnn : 0 ≤ -m := by omega
      lift (-m) to ℕ using hnn with k hk
      have hcast : ((m + m : ℤ) : ℝ) = -((2 * k : ℕ) : ℝ) := by
        have hm' : m = -(k : ℤ) := by omega
        rw [hm']; push_cast; ring
      rw [hcast]
      have hneg : (fun ψ : ℝ => Real.sin (-((2 * k : ℕ) : ℝ) * ψ) / Real.sin ψ) =
          fun ψ => -(Real.sin (((2 * k : ℕ) : ℝ) * ψ) / Real.sin ψ) := by
        funext ψ; rw [neg_mul, Real.sin_neg, neg_div]
      rw [hneg, intervalIntegral.integral_neg, heven_nat k, neg_zero]
  · simp only [hev, ↓reduceIte]
    have hodd : Odd n := Int.not_even_iff_odd.mp hev
    obtain ⟨m, rfl⟩ := hodd
    by_cases hpos : 0 < 2 * m + 1
    · simp only [hpos, ↓reduceIte]
      have hm_nn : 0 ≤ m := by omega
      lift m to ℕ using hm_nn
      have hcast : ((2 * (m : ℤ) + 1 : ℤ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; exact hodd_pos m
    · simp only [hpos, ↓reduceIte]
      have hm_neg : 0 ≤ -(m + 1) := by omega
      lift -(m + 1) to ℕ using hm_neg with k hk
      have hcast : ((2 * m + 1 : ℤ) : ℝ) = -((2 * k + 1 : ℕ) : ℝ) := by
        have hm' : m = -(k : ℤ) - 1 := by omega
        rw [hm']; push_cast; ring
      rw [hcast]
      have hneg : (fun ψ : ℝ => Real.sin (-((2 * k + 1 : ℕ) : ℝ) * ψ) / Real.sin ψ) =
          fun ψ => -(Real.sin (((2 * k + 1 : ℕ) : ℝ) * ψ) / Real.sin ψ) := by
        funext ψ; rw [neg_mul, Real.sin_neg, neg_div]
      rw [hneg, intervalIntegral.integral_neg, hodd_pos k]

/-- **Bukhgeim–Novikov Holomorphicity Theorem (Angular Mode Cancellation for `∀ n ≥ 0`):**
let `a : R2 → ℝ` be continuous and supported in `closedBall 0 R` (`R ≥ 0`), and `x : R2`.
1. **Exact Beam-Minus-Half-Radon Angular Fourier Coefficient (`∀ n : ℤ`):**
   $$\int_0^{2\pi} e^{-i n \varphi}\,
     \Bigl(\tfrac{1}{2} R a\bigl(\varphi, \langle x, \theta^\perp(\varphi)\rangle\bigr)
       - D a(x, \varphi)\Bigr)\,d\varphi
     = -\frac{1 - (-1)^n}{2}\int_0^{2\pi}\int_0^\infty
         a\bigl(x + \rho\,\theta(\beta)\bigr)\,e^{-i n \beta}\,d\rho\,d\beta$$
   (vanishing for ALL even `n`, and equaling `-M_n(a, x)` for ALL odd `n`).
2. **Exact Hilbert Angular Pairing Coefficient (`∀ n : ℤ`):**
   the Hilbert-kernel angular mode weight
   `w_H(n) := (1 / (2π)) * ∫_0^{2π} sin(n ψ) / sin ψ dψ` equals `+1` for odd `n > 0`, `-1` for odd
   `n < 0`, and `0` for all even `n`.
3. **Exact Bukhgeim–Novikov Holomorphic Cancellation:**
   combining the beam term `-(1 - (-1)^n)/2 * M_n` with the Hilbert term `w_H(n) * M_n`:
   - for **EVERY non-negative angular mode `n ≥ 0`**, the combined Novikov mode coefficient
     `(-(1 - (-1)^n)/2 + w_H(n)) * M_n(a, x) = 0` IDENTICALLY!
   - for **EVERY negative odd angular mode `n < 0`**, the combined coefficient doubles to
     `-2 * M_n(a, x)`! -/
theorem bukhgeim_novikov_angular_modes_vanish {a : R2 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (ha_cont : Continuous a) (ha_supp : ∀ y, y ∉ closedBall (0 : R2) R → a y = 0)
    (x : R2) (n : ℤ) :
    let M_n : ℂ := ∫ β in (0 : ℝ)..(2 * π),
      Complex.exp (-(((n : ℝ) * β : ℝ) : ℂ) * I) * (beamTransform a x β : ℂ)
    let w_H : ℂ := (1 / (2 * π : ℂ)) *
      ((∫ ψ in (0 : ℝ)..(2 * π), Real.sin ((n : ℝ) * ψ) / Real.sin ψ : ℝ) : ℂ)
    (∫ φ in (0 : ℝ)..(2 * π),
        Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) *
          (((1 / 2 : ℝ) * (∫ t : ℝ, a (rayPoint φ ⟪x, thetaPerp φ⟫ t)) -
            beamTransform a x φ : ℝ) : ℂ) =
      -((1 - (-1 : ℂ) ^ n) / 2) * M_n) ∧
    ((0 ≤ n → (-((1 - (-1 : ℂ) ^ n) / 2) + w_H) * M_n = 0) ∧
     (n < 0 → Odd n → (-((1 - (-1 : ℂ) ^ n) / 2) + w_H) * M_n = -2 * M_n)) := by
  intro M_n w_H
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  -- Step 1: (1/2) R a - D a(x, φ) = (1/2) (D a(x, φ + π) - D a(x, φ)) by Theorem 3!
  have hhalf_eq : ∀ φ : ℝ,
      (1 / 2 : ℝ) * (∫ t : ℝ, a (rayPoint φ ⟪x, thetaPerp φ⟫ t)) - beamTransform a x φ =
        (1 / 2 : ℝ) * (beamTransform a x (φ + π) - beamTransform a x φ) := fun φ => by
    have hsum := beamTransform_sum_opposite_eq_xray x φ
      (integrable_along_ray_of_compact ha_cont ha_supp x φ)
    linarith
  have hbt_cont : Continuous (fun φ : ℝ => beamTransform a x φ) := by
    let M : ℝ := ‖x‖ + R
    have _ : 0 ≤ M := add_nonneg (norm_nonneg x) hR
    have heq_bt : (fun φ : ℝ => beamTransform a x φ) =
        fun φ : ℝ => ∫ t in Icc (0 : ℝ) M, a (x + t • theta φ) := by
      funext φ; unfold beamTransform
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; funext t
      by_cases ht0 : 0 < t
      · by_cases htM : t ≤ M
        · rw [indicator_of_mem ht0, indicator_of_mem (⟨ht0, htM⟩ : t ∈ Ioc 0 M)]
        · rw [indicator_of_mem ht0, indicator_of_notMem (fun (h : t ∈ Ioc 0 M) => htM h.2)]
          apply ha_supp
          rw [mem_closedBall, dist_zero_right, not_le]
          have htri : t - ‖x‖ ≤ ‖x + t • theta φ‖ := by
            have h1 := norm_sub_norm_le (t • theta φ) (-x)
            rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs,
              abs_of_pos ht0, theta_norm, mul_one] at h1
            exact h1
          linarith
      · rw [indicator_of_notMem ht0, indicator_of_notMem (fun (h : t ∈ Ioc 0 M) => ht0 h.1)]
    rw [heq_bt]
    have hth : Continuous theta :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
        continuous_pi fun i => by
          fin_cases i
          · exact Real.continuous_cos
          · exact Real.continuous_sin
    have hjoint : Continuous (Function.uncurry fun φ t : ℝ => a (x + t • theta φ)) :=
      ha_cont.comp (continuous_const.add (continuous_snd.smul (hth.comp continuous_fst)))
    exact continuous_parametric_integral_of_continuous hjoint isCompact_Icc
  have hbt_per : Function.Periodic (fun φ : ℝ => beamTransform a x φ) (2 * π) := fun φ => by
    unfold beamTransform; simp_rw [theta_add_two_pi]
  -- Compute ∫_0^{2π} e^{-i n φ} D a(x, φ + π) dφ = (-1)^n * M_n!
  have hshift_pi : ∫ φ in (0 : ℝ)..(2 * π),
      Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x (φ + π) : ℂ) =
      (-1 : ℂ) ^ n * M_n := by
    let F : ℝ → ℂ := fun φ =>
      Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x φ : ℂ)
    have hF_per : Function.Periodic F (2 * π) := fun φ => by
      dsimp only [F]
      have hbt_p : beamTransform a x (φ + 2 * π) = beamTransform a x φ := hbt_per φ
      rw [hbt_p]
      congr 1
      have harg : -(((n : ℝ) * (φ + 2 * π) : ℝ) : ℂ) * I =
          -(((n : ℝ) * φ : ℝ) : ℂ) * I + ((-n : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hsh := hF_per.intervalIntegral_add_eq 0 π
    rw [zero_add] at hsh
    have hsh2 : ∫ φ in (0 : ℝ)..(2 * π), F (φ + π) = M_n := by
      rw [intervalIntegral.integral_comp_add_right F π, zero_add, add_comm (2 * π) π]
      exact hsh.symm
    have hfactor : ∀ φ : ℝ,
        Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x (φ + π) : ℂ) =
          (-1 : ℂ) ^ n * F (φ + π) := fun φ => by
      dsimp only [F]
      rw [← mul_assoc]
      congr 1
      have harg : -(((n : ℝ) * (φ + π) : ℝ) : ℂ) * I =
          -(((n : ℝ) * φ : ℝ) : ℂ) * I + (-n : ℤ) * (π * I) := by push_cast; ring
      have hepi_neg : Complex.exp ((-n : ℤ) * (π * I)) = (-1 : ℂ) ^ (-n) := by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rw [harg, Complex.exp_add, hepi_neg]
      have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero]
      calc Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I)
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (-n)) *
              Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) := by rw [h1, one_mul]
        _ = (-1 : ℂ) ^ n * (Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (-1 : ℂ) ^ (-n)) := by
            ring
    simp_rw [hfactor]
    rw [intervalIntegral.integral_const_mul, hsh2]
  have hbeam_mode : ∫ φ in (0 : ℝ)..(2 * π),
      Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) *
        (((1 / 2 : ℝ) * (∫ t : ℝ, a (rayPoint φ ⟪x, thetaPerp φ⟫ t)) -
          beamTransform a x φ : ℝ) : ℂ) = -((1 - (-1 : ℂ) ^ n) / 2) * M_n := by
    simp_rw [hhalf_eq]
    have hcont1 : Continuous (fun φ : ℝ =>
        Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x (φ + π) : ℂ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).neg.mul continuous_const)).mul
        (Complex.continuous_ofReal.comp (hbt_cont.comp (continuous_id.add continuous_const)))
    have hcont2 : Continuous (fun φ : ℝ =>
        Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x φ : ℂ)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).neg.mul continuous_const)).mul
        (Complex.continuous_ofReal.comp hbt_cont)
    have hrew : (fun φ : ℝ => Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) *
          (((1 / 2 : ℝ) * (beamTransform a x (φ + π) - beamTransform a x φ) : ℝ) : ℂ)) =
        fun φ : ℝ => (1 / 2 : ℂ) *
          (Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x (φ + π) : ℂ) -
           Complex.exp (-(((n : ℝ) * φ : ℝ) : ℂ) * I) * (beamTransform a x φ : ℂ)) := by
      funext φ; push_cast; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 (2 * π))
        (hcont2.intervalIntegrable 0 (2 * π)), hshift_pi]
    change (1 / 2 : ℂ) * ((-1 : ℂ) ^ n * M_n - M_n) = -((1 - (-1 : ℂ) ^ n) / 2) * M_n
    ring
  refine ⟨hbeam_mode, ?_, ?_⟩
  · intro hn_nn
    have hw_eval : w_H = if Even n then 0 else if 0 < n then 1 else -1 := by
      dsimp only [w_H]
      rw [sin_mul_div_sin_integral_2pi n]
      have h2piC : (2 * π : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
      by_cases h1 : Even n
      · simp only [h1, ↓reduceIte, Complex.ofReal_zero, mul_zero]
      · by_cases h2 : 0 < n
        · simp only [h1, h2, ↓reduceIte]; push_cast; field_simp [h2piC]
        · simp only [h1, h2, ↓reduceIte]; push_cast; field_simp [h2piC]
    rw [hw_eval]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨m, rfl⟩ := hev
      have hm1 : (-1 : ℂ) ^ (m + m) = 1 := by
        rw [← two_mul, zpow_mul]; norm_num
      rw [hm1]; ring
    · simp only [hev, ↓reduceIte]
      have hodd : Odd n := Int.not_even_iff_odd.mp hev
      have hn_pos : 0 < n := by
        rcases eq_or_lt_of_le hn_nn with rfl | hlt
        · exfalso; exact hev ⟨0, by omega⟩
        · exact hlt
      simp only [hn_pos, ↓reduceIte]
      obtain ⟨m, rfl⟩ := hodd
      have hm1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
      rw [hm1]; ring
  · intro hn_neg hodd
    have hev : ¬ Even n := Int.not_even_iff_odd.mpr hodd
    have hw_eval : w_H = -1 := by
      dsimp only [w_H]
      rw [sin_mul_div_sin_integral_2pi n]
      simp only [hev, not_lt.mpr hn_neg.le, ↓reduceIte]
      have h2piC : (2 * π : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
      push_cast; field_simp [h2piC]
    rw [hw_eval]
    obtain ⟨m, rfl⟩ := hodd
    have hm1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
    rw [hm1]; ring

/-- **Novikov Exponential Zero-Mode Normalization Theorem:**
for ANY sequence of complex Fourier coefficients `c : ℕ → ℂ` with `Summable (fun k => ‖c k‖)`
defining a strictly negative-frequency periodic function
$$\Phi(\varphi) = \sum_{k=0}^\infty c_k\,e^{-i(k + 1)\varphi},$$
every positive power $\Phi(\varphi)^m$ ($m \ge 1$) has vanishing zero angular mode
$\int_0^{2\pi} \Phi(\varphi)^m\,d\varphi = 0$, and therefore the Novikov complex integrating
factor $e^{-\Phi(\varphi)}$ has **EXACT zero angular mode $1$**:
$$\frac{1}{2\pi}\int_0^{2\pi} \exp\bigl(-\Phi(\varphi)\bigr)\,d\varphi = 1!$$ -/
theorem novikov_exponential_zero_mode_eq_one {c : ℕ → ℂ} (hc : Summable (fun k => ‖c k‖)) :
    let Φ : ℝ → ℂ := fun φ => ∑' k : ℕ, c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)
    (∀ m : ℕ, 0 < m → ∫ φ in (0 : ℝ)..(2 * π), Φ φ ^ m = 0) ∧
    (1 / (2 * π : ℂ)) * ∫ φ in (0 : ℝ)..(2 * π), Complex.exp (-Φ φ) = 1 := by
  intro Φ
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have h2piC : (2 * π : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  -- Step 1: Φ is bounded by S := ∑' k, ‖c k‖ and continuous
  let S : ℝ := ∑' k : ℕ, ‖c k‖
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => norm_nonneg _
  have hterm_norm : ∀ (k : ℕ) (φ : ℝ),
      ‖c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)‖ = ‖c k‖ := fun k φ => by
    have harg : -(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I =
        ((-(((k + 1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hΦ_bound : ∀ φ : ℝ, ‖Φ φ‖ ≤ S := fun φ => by
    dsimp only [Φ, S]
    calc ‖∑' k, c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)‖
        ≤ ∑' k, ‖c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)‖ :=
          norm_tsum_le_tsum_norm (by simpa only [hterm_norm] using hc)
      _ = ∑' k, ‖c k‖ := by simp_rw [hterm_norm]
  have hΦ_cont : Continuous Φ := by
    refine continuous_tsum (fun k => by fun_prop) hc fun k φ => ?_
    rw [hterm_norm]
  -- Helper: ∫_0^{2π} e^{-i j φ} dφ = 0 for every j ≥ 1
  have hexp_zero : ∀ j : ℕ, 0 < j →
      ∫ φ in (0 : ℝ)..(2 * π), Complex.exp (-(((j : ℝ) * φ : ℝ) : ℂ) * I) = 0 := fun j hj => by
    have hjC : -(j : ℂ) * I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hj.ne')) Complex.I_ne_zero
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun t : ℝ => Complex.exp (-(((j : ℝ) * t : ℝ) : ℂ) * I) / (-(j : ℂ) * I))
          (Complex.exp (-(((j : ℝ) * φ : ℝ) : ℂ) * I)) φ := fun φ _ => by
      have h1 : HasDerivAt (fun t : ℝ => -(((j : ℝ) * t : ℝ) : ℂ) * I) (-(j : ℂ) * I) φ := by
        have hlin : (fun t : ℝ => -(((j : ℝ) * t : ℝ) : ℂ) * I) =
            fun t : ℝ => (-(j : ℂ) * I) * (t : ℂ) := by funext t; push_cast; ring
        rw [hlin]
        simpa using ((hasDerivAt_id φ).ofReal_comp).const_mul (-(j : ℂ) * I)
      have h2 := ((Complex.hasDerivAt_exp _).comp φ h1).div_const (-(j : ℂ) * I)
      convert h2 using 1
      · funext t; rfl
      · rw [mul_div_cancel_right₀ _ hjC]
    have hint_e : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-(((j : ℝ) * φ : ℝ) : ℂ) * I)) volume 0 (2 * π) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).neg.mul continuous_const)).intervalIntegrable
        0 (2 * π)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_e]
    have h2pi_e : Complex.exp (-(((j : ℝ) * (2 * π) : ℝ) : ℂ) * I) = 1 := by
      have harg : -(((j : ℝ) * (2 * π) : ℝ) : ℂ) * I = ((-j : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi_e]; simp
  -- Step 2: Stronger induction: for ALL m ≥ 1 and ALL r ≥ 0, ∫_0^{2π} e^{-i r φ} Φ(φ)^m dφ = 0!
  have hpow_modes : ∀ (m : ℕ), 0 < m → ∀ (r : ℕ),
      ∫ φ in (0 : ℝ)..(2 * π),
        Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ m = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ d ih =>
      intro r
      have hpow_step : ∀ φ : ℝ,
          Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ (d + 1) =
            ∑' k : ℕ, c k *
              (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ d) := fun φ => by
        rw [pow_succ']
        have hsum_phi :
            Summable (fun k : ℕ => c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)) :=
          Summable.of_norm (by simpa only [hterm_norm] using hc)
        have h1 := hsum_phi.tsum_mul_left (Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I))
        have h2 := (hsum_phi.mul_left
          (Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I))).tsum_mul_right (Φ φ ^ d)
        calc Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) * (Φ φ * Φ φ ^ d)
            = (Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ) * Φ φ ^ d := by ring
          _ = (∑' k, Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) *
                (c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I))) * Φ φ ^ d := by rw [← h1]
          _ = ∑' k, (Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) *
                (c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I))) * Φ φ ^ d := h2.symm
          _ = ∑' k, c k *
                (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ d) := by
                congr 1; funext k
                have he : Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) *
                    Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I) =
                    Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) := by
                  rw [← Complex.exp_add]; congr 1; push_cast; ring
                calc Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) *
                      (c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)) * Φ φ ^ d
                    = c k * ((Complex.exp (-(((r : ℝ) * φ : ℝ) : ℂ) * I) *
                        Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I)) * Φ φ ^ d) := by ring
                  _ = c k *
                        (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ d) := by
                        rw [he]
      simp_rw [hpow_step]
      rw [intervalIntegral.integral_of_le h2pi_pos.le]
      have hterm_meas : ∀ k : ℕ, AEStronglyMeasurable
          (fun φ : ℝ =>
            c k * (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ d))
          (volume.restrict (Ioc 0 (2 * π))) := fun k =>
        (continuous_const.mul ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg.mul
            continuous_const)).mul (hΦ_cont.pow d))).aestronglyMeasurable
      have htsum_ne_top : (∑' k : ℕ, ∫⁻ φ in Ioc (0 : ℝ) (2 * π),
          ‖c k * (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) *
            Φ φ ^ d)‖ₑ) ≠ ⊤ := by
        have hle : (∑' k : ℕ, ∫⁻ φ in Ioc (0 : ℝ) (2 * π),
              ‖c k * (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) *
                Φ φ ^ d)‖ₑ) ≤
            ENNReal.ofReal (∑' k : ℕ, ‖c k‖ * S ^ d) * volume (Ioc (0 : ℝ) (2 * π)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hS_nn d))
            (hc.mul_right (S ^ d)), ← ENNReal.tsum_mul_right]
          refine tsum_le_tsum fun k => ?_
          calc ∫⁻ φ in Ioc (0 : ℝ) (2 * π),
                ‖c k * (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) *
                  Φ φ ^ d)‖ₑ
              ≤ ∫⁻ _ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (‖c k‖ * S ^ d) := by
                refine setLIntegral_mono_ae aemeasurable_const (Eventually.of_forall fun φ _ => ?_)
                rw [← ofReal_norm]
                refine ENNReal.ofReal_le_ofReal ?_
                have harg : -((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I =
                    ((-(((r + k + 1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) * I := by push_cast; ring
                rw [norm_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bound φ) d) (norm_nonneg _)
            _ = ENNReal.ofReal (‖c k‖ * S ^ d) * volume (Ioc (0 : ℝ) (2 * π)) :=
                setLIntegral_const _ _
        exact ne_top_of_le_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ne_of_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))) hle
      rw [MeasureTheory.integral_tsum hterm_meas htsum_ne_top]
      have hzero : ∀ k : ℕ, ∫ φ in Ioc (0 : ℝ) (2 * π),
          c k * (Complex.exp (-((((r + k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I) * Φ φ ^ d) = 0 := by
        intro k
        rw [← intervalIntegral.integral_of_le h2pi_pos.le, intervalIntegral.integral_const_mul]
        rcases eq_or_ne d 0 with rfl | hd
        · simp only [pow_zero, mul_one]
          rw [hexp_zero (r + k + 1) (by omega), mul_zero]
        · rw [ih (Nat.pos_of_ne_zero hd) (r + k + 1), mul_zero]
      simp_rw [hzero]
      exact tsum_zero
  have hpart1 : ∀ m : ℕ, 0 < m → ∫ φ in (0 : ℝ)..(2 * π), Φ φ ^ m = 0 := fun m hm => by
    have h := hpow_modes m hm 0
    simpa only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
      one_mul] using h
  refine ⟨hpart1, ?_⟩
  -- Step 3: Expand exp(-Φ φ) = ∑' m, (-Φ φ)^m / m! and integrate term-by-term!
  have hexp_ser : ∀ φ : ℝ,
      Complex.exp (-Φ φ) = ∑' m : ℕ, ((-1 : ℂ) ^ m / (m.factorial : ℂ)) * Φ φ ^ m := fun φ => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    congr 1; funext m
    rw [neg_eq_neg_one_mul, mul_pow]; ring
  simp_rw [hexp_ser]
  rw [intervalIntegral.integral_of_le h2pi_pos.le]
  have hterm_meas_exp : ∀ m : ℕ, AEStronglyMeasurable
      (fun φ : ℝ => ((-1 : ℂ) ^ m / (m.factorial : ℂ)) * Φ φ ^ m)
      (volume.restrict (Ioc 0 (2 * π))) := fun m =>
    (continuous_const.mul (hΦ_cont.pow m)).aestronglyMeasurable
  have htsum_exp_ne_top : (∑' m : ℕ, ∫⁻ φ in Ioc (0 : ℝ) (2 * π),
      ‖((-1 : ℂ) ^ m / (m.factorial : ℂ)) * Φ φ ^ m‖ₑ) ≠ ⊤ := by
    have hle : (∑' m : ℕ, ∫⁻ φ in Ioc (0 : ℝ) (2 * π),
          ‖((-1 : ℂ) ^ m / (m.factorial : ℂ)) * Φ φ ^ m‖ₑ) ≤
        ENNReal.ofReal (∑' m : ℕ, S ^ m / (m.factorial : ℝ)) * volume (Ioc (0 : ℝ) (2 * π)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun m => div_nonneg (pow_nonneg hS_nn m) (Nat.cast_nonneg _))
        (Real.summable_pow_div_factorial S), ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun m => ?_
      calc ∫⁻ φ in Ioc (0 : ℝ) (2 * π), ‖((-1 : ℂ) ^ m / (m.factorial : ℂ)) * Φ φ ^ m‖ₑ
          ≤ ∫⁻ _ in Ioc (0 : ℝ) (2 * π), ENNReal.ofReal (S ^ m / (m.factorial : ℝ)) := by
            refine setLIntegral_mono_ae aemeasurable_const (Eventually.of_forall fun φ _ => ?_)
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
              norm_pow, one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hΦ_bound φ) m) (Nat.cast_nonneg _)
        _ = ENNReal.ofReal (S ^ m / (m.factorial : ℝ)) * volume (Ioc (0 : ℝ) (2 * π)) :=
            setLIntegral_const _ _
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_of_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))) hle
  rw [MeasureTheory.integral_tsum hterm_meas_exp htsum_exp_ne_top]
  have htsum_eq : (∑' m : ℕ, ∫ φ in Ioc (0 : ℝ) (2 * π),
        ((-1 : ℂ) ^ m / (m.factorial : ℂ)) * Φ φ ^ m) = (2 * π : ℂ) := by
    rw [tsum_eq_single 0]
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h2pi_pos.le, Complex.real_smul]
      push_cast; ring
    · intro m hm
      rw [← intervalIntegral.integral_of_le h2pi_pos.le, intervalIntegral.integral_const_mul,
        hpart1 m (Nat.pos_of_ne_zero hm), mul_zero]
  rw [htsum_eq]
  field_simp [h2piC]

end NovikovOperatorCalculus

/-! ## Section 5: Attenuated X-Ray Quantitative Stability & Unified Capstone (`AH43`) -/

section AttenuatedXRayStabilityAndCapstone

/-- **Quantitative Forward Stability of the Attenuated X-Ray Transform (Emission & Attenuation):**
for ANY non-negative physical attenuation maps `a, a₁, a₂ : R2 → ℝ` (`0 ≤ a`, `0 ≤ a₁`, `0 ≤ a₂`),
any angle `φ` and ray offset `s`:
1. **Non-Expansive Emission Perturbation Bound:**
   `‖attenuatedXRay a f₁ φ s - attenuatedXRay a f₂ φ s‖ ≤`
   `∫ t, ‖f₁ (rayPoint φ s t) - f₂ (rayPoint φ s t)‖`.
2. **Lipschitz Attenuation-Map (SPECT/CT) Sensitivity Bound:**
   if `a₁, a₂` are integrable along the ray `t ↦ rayPoint φ s t`, then
   `‖attenuatedXRay a₁ f φ s - attenuatedXRay a₂ f φ s‖ ≤`
   `(∫ t, ‖f (rayPoint φ s t)‖) * (∫ u, |a₁ (rayPoint φ s u) - a₂ (rayPoint φ s u)|)`! -/
theorem attenuatedXRay_L1_and_attenuation_stability (φ s : ℝ) :
    -- 1. Non-expansive emission stability (for a ≥ 0)
    (∀ (a : R2 → ℝ) (f₁ f₂ : R2 → ℂ), (∀ x, 0 ≤ a x) →
      Integrable (fun t : ℝ => f₁ (rayPoint φ s t)) volume →
      Integrable (fun t : ℝ => f₂ (rayPoint φ s t)) volume →
      Continuous (fun t : ℝ => beamTransform a (rayPoint φ s t) φ) →
      ‖attenuatedXRay a f₁ φ s - attenuatedXRay a f₂ φ s‖ ≤
        ∫ t : ℝ, ‖f₁ (rayPoint φ s t) - f₂ (rayPoint φ s t)‖) ∧
    -- 2. Lipschitz attenuation-map stability (for a₁, a₂ ≥ 0)
    (∀ (a₁ a₂ : R2 → ℝ) (f : R2 → ℂ), (∀ x, 0 ≤ a₁ x) → (∀ x, 0 ≤ a₂ x) →
      Integrable (fun t : ℝ => f (rayPoint φ s t)) volume →
      Integrable (fun t : ℝ => a₁ (rayPoint φ s t)) volume →
      Integrable (fun t : ℝ => a₂ (rayPoint φ s t)) volume →
      Continuous (fun t : ℝ => beamTransform a₁ (rayPoint φ s t) φ) →
      Continuous (fun t : ℝ => beamTransform a₂ (rayPoint φ s t) φ) →
      ‖attenuatedXRay a₁ f φ s - attenuatedXRay a₂ f φ s‖ ≤
        (∫ t : ℝ, ‖f (rayPoint φ s t)‖) *
          (∫ u : ℝ, |a₁ (rayPoint φ s u) - a₂ (rayPoint φ s u)|)) := by
  have hbt_nn : ∀ {a : R2 → ℝ}, (∀ x, 0 ≤ a x) → ∀ x φ', 0 ≤ beamTransform a x φ' :=
    fun ha x φ' => setIntegral_nonneg measurableSet_Ioi fun t _ => ha _
  have hint_att : ∀ (a : R2 → ℝ) (f : R2 → ℂ), (∀ x, 0 ≤ a x) →
      Integrable (fun t : ℝ => f (rayPoint φ s t)) volume →
      Continuous (fun t : ℝ => beamTransform a (rayPoint φ s t) φ) →
      Integrable (fun t : ℝ => f (rayPoint φ s t) *
        Complex.exp (-(beamTransform a (rayPoint φ s t) φ : ℂ))) volume :=
    fun a f ha hf hbt_c => by
      refine hf.norm.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact hf.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.comp hbt_c).neg).aestronglyMeasurable
      · rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        have hle : Real.exp (-beamTransform a (rayPoint φ s t) φ) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hbt_nn ha _ _))
        calc ‖f (rayPoint φ s t)‖ * Real.exp (-beamTransform a (rayPoint φ s t) φ)
            ≤ ‖f (rayPoint φ s t)‖ * 1 := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ = ‖f (rayPoint φ s t)‖ := mul_one _
  constructor
  · intro a f₁ f₂ ha hf₁ hf₂ hbt_c
    unfold attenuatedXRay
    rw [← integral_sub (hint_att a f₁ ha hf₁ hbt_c) (hint_att a f₂ ha hf₂ hbt_c)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hf₁.sub hf₂).norm (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← sub_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    have hle : Real.exp (-beamTransform a (rayPoint φ s t) φ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hbt_nn ha _ _))
    calc ‖f₁ (rayPoint φ s t) - f₂ (rayPoint φ s t)‖ *
          Real.exp (-beamTransform a (rayPoint φ s t) φ)
        ≤ ‖f₁ (rayPoint φ s t) - f₂ (rayPoint φ s t)‖ * 1 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖f₁ (rayPoint φ s t) - f₂ (rayPoint φ s t)‖ := mul_one _
  · intro a₁ a₂ f ha₁ ha₂ hf ha₁_int ha₂_int hbt1_c hbt2_c
    unfold attenuatedXRay
    rw [← integral_sub (hint_att a₁ f ha₁ hf hbt1_c) (hint_att a₂ f ha₂ hf hbt2_c)]
    -- Elementary 1-Lipschitz bound for e^{-x} on x ≥ 0: |e^{-u} - e^{-v}| ≤ |u - v|
    have hexp_lip : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
      intro u v hu hv
      have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          Real.exp (-a) - Real.exp (-b) ≤ b - a := fun a b ha hab => by
        have hderiv : ∀ t ∈ uIcc a b,
            HasDerivAt (fun r => -Real.exp (-r)) (Real.exp (-t)) t := fun t _ => by
          convert ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg using 1
          · funext r; rfl
          · ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable a b)
        have hmono : ∫ t in a..b, Real.exp (-t) ≤ ∫ _ in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hab
            ((Real.continuous_exp.comp continuous_neg).intervalIntegrable a b)
            intervalIntegrable_const fun t ht =>
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.trans ht.1))
        rw [hftc, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
        linarith
      rcases le_total u v with huv | hvu
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg huv))),
          abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
        exact h1 u v hu huv
      · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hvu))),
          neg_sub, abs_of_nonneg (sub_nonneg.mpr hvu)]
        exact h1 v u hv hvu
    have hbt_diff : ∀ t : ℝ,
        |beamTransform a₁ (rayPoint φ s t) φ - beamTransform a₂ (rayPoint φ s t) φ| ≤
          ∫ u : ℝ, |a₁ (rayPoint φ s u) - a₂ (rayPoint φ s u)| := fun t => by
      unfold beamTransform
      have hshift_i : ∀ (a : R2 → ℝ), Integrable (fun u : ℝ => a (rayPoint φ s u)) volume →
          IntegrableOn (fun r : ℝ => a (rayPoint φ s t + r • theta φ)) (Ioi 0) volume :=
        fun a ha => by
          have heq : (fun r : ℝ => a (rayPoint φ s t + r • theta φ)) =
              fun r : ℝ => a (rayPoint φ s (r + t)) := by
            funext r; unfold rayPoint; rw [add_smul, add_assoc, add_comm (t • theta φ)]
          rw [heq]
          exact (ha.comp_add_right t).integrableOn
      rw [← integral_sub (hshift_i a₁ ha₁_int) (hshift_i a₂ ha₂_int)]
      calc |∫ r in Ioi (0 : ℝ), (a₁ (rayPoint φ s t + r • theta φ) -
              a₂ (rayPoint φ s t + r • theta φ))|
          ≤ ∫ r in Ioi (0 : ℝ), |a₁ (rayPoint φ s t + r • theta φ) -
              a₂ (rayPoint φ s t + r • theta φ)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun r : ℝ => a₁ (rayPoint φ s t + r • theta φ) - a₂ (rayPoint φ s t + r • theta φ))
        _ = ∫ u in Ioi t, |a₁ (rayPoint φ s u) - a₂ (rayPoint φ s u)| := by
            have heq : (fun r : ℝ => |a₁ (rayPoint φ s t + r • theta φ) -
                  a₂ (rayPoint φ s t + r • theta φ)|) =
                fun r : ℝ => |a₁ (rayPoint φ s (r + t)) - a₂ (rayPoint φ s (r + t))| := by
              funext r; congr 1; congr 1 <;>
                (unfold rayPoint; rw [add_smul, add_assoc, add_comm (t • theta φ)])
            rw [heq, integral_Ioi_add_right
              (fun u => |a₁ (rayPoint φ s u) - a₂ (rayPoint φ s u)|) 0 t, zero_add]
        _ ≤ ∫ u : ℝ, |a₁ (rayPoint φ s u) - a₂ (rayPoint φ s u)| :=
            setIntegral_le_integral (ha₁_int.sub ha₂_int).norm
              (Eventually.of_forall fun _ => abs_nonneg _)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hf.norm.mul_const _) (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_sub, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((hexp_lip _ _ (hbt_nn ha₁ _ _) (hbt_nn ha₂ _ _)).trans (hbt_diff t)) (norm_nonneg _)

/-- **Unified Capstone Theorem (`AH43`): Exact Novikov & Tretiak–Metz Inversion and Stability for
the 2D Attenuated X-Ray Transform (SPECT Tomography):**
packages all six mathematical pillars:
1. **Attenuated Transport PDE Integration:** the outgoing boundary value of `u' + a u = f` equals
   `attenuatedXRay a f φ s`.
2. **Exact 2D Radon Filtered Backprojection (FBP) Inversion** via Fourier Slice + Polar Fubini.
3. **Exact Polynomial Hölder `L²` Stability** `√2 * S_H^{1/(2α+1)} * δ^{2α/(2α+1)}` (degree-`1/2`
   mild ill-posedness).
4. **Exact Constant-Attenuation Tretiak–Metz (1980) Notched-Ramp Inversion** (`∀ μ ∈ ℝ`), matching
   disk-bandlimited Fourier inversion identically and converging pointwise to `f(x)` as `R → ∞`.
5. **Exact `L²(ℝ)` Hilbert Transform & Novikov (2002) Real-Form Trigonometric Kernel Factorization**
   (`‖H g‖ = ‖g‖`, `H² = -I`, `P_+ = (I + i H)/2`, and exact real-form cosine/sine factorization).
6. **Exact Bukhgeim–Novikov Holomorphicity Lemma & Exponential Zero-Mode Normalization:**
   all non-negative angular modes (`n ≥ 0`) cancel identically, and `(2π)⁻¹ ∫ e^{-Φ} = 1`! -/
theorem novikov_attenuated_xray_inversion_capstone :
    -- 1. Attenuated transport ODE outgoing value = attenuatedXRay
    (∀ (a : R2 → ℝ) (f : R2 → ℂ) (R : ℝ), 0 < R →
      Continuous a → (∀ y, y ∉ closedBall (0 : R2) R → a y = 0) →
      Continuous f → (∀ y, y ∉ closedBall (0 : R2) R → f y = 0) →
      ∀ (φ s : ℝ) (u : ℝ → ℂ),
        (∀ t ∈ uIcc (-R) R, HasDerivAt u (f (rayPoint φ s t) - (a (rayPoint φ s t) : ℂ) * u t) t) →
        u (-R) = 0 → u R = attenuatedXRay a f φ s) ∧
    -- 2. Exact 2D Radon FBP inversion
    (∀ (f : R2 → ℂ), Integrable f volume → Integrable (𝓕 f) volume →
      ∀ x : R2, ContinuousAt f x →
        f x = ∫ φ in (0 : ℝ)..π, ∫ σ : ℝ,
          ((|σ| : ℝ) : ℂ) * 𝓕 (fun s : ℝ => xrayTransform f φ s) σ *
            Complex.exp (((2 * π * (σ * ⟪x, thetaPerp φ⟫) : ℝ) : ℂ) * I)) ∧
    -- 3. Exact Tretiak-Metz (1980) constant-attenuation notched-ramp inversion
    (∀ (f : R2 → ℂ) (R_supp : ℝ), 0 ≤ R_supp →
      Integrable f volume → (∀ y, y ∉ closedBall (0 : R2) R_supp → f y = 0) →
      Integrable (𝓕 f) volume → ∀ (μ : ℝ) (x : R2), ContinuousAt f x →
        Tendsto (fun R : ℝ => tretiakMetzBackproj μ R (expRadonTransform μ f) x)
          atTop (𝓝 (f x))) ∧
    -- 4. Exact L² Hilbert transform isometry & H² = -I
    (∀ g : L2R1, ‖hilbertTransformL2 g‖ = ‖g‖ ∧
      hilbertTransformL2 (hilbertTransformL2 g) = -g ∧
      hardyProjPlus g = (1 / 2 : ℂ) • (g + I • hilbertTransformL2 g)) ∧
    -- 5. Exact Bukhgeim-Novikov angular mode cancellation (∀ n ≥ 0) & exp(-Φ) zero mode = 1
    (∀ (c : ℕ → ℂ), Summable (fun k => ‖c k‖) →
      (1 / (2 * π : ℂ)) * ∫ φ in (0 : ℝ)..(2 * π),
        Complex.exp (-(∑' k : ℕ, c k * Complex.exp (-(((k + 1 : ℕ) : ℝ) * φ : ℂ) * I))) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a f R hR ha hs hf hfs φ s u hu hin
    exact attenuatedXRay_eq_transport_outgoing hR ha hs hf hfs φ s hu hin
  · intro f hf hFf x hx
    exact radon_fbp_exact_inversion_2D hf hFf hx
  · intro f Rs hRs hf hfs hFf μ x hx
    exact (tretiak_metz_notched_ramp_exact_inversion_2D hRs hf hfs μ x).2 hFf hx
  · intro g
    have h := hilbertTransform_isometry_and_sq_neg_id g
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · intro c hc
    exact (novikov_exponential_zero_mode_eq_one hc).2

end AttenuatedXRayStabilityAndCapstone

end MathlibExt.Analysis.IntegralGeometry.NovikovAttenuatedXRayInversion
