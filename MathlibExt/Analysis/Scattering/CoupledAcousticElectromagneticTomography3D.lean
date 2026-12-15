/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coupled Acoustic–Electromagnetic (Acousto-Electric) Tomography in 3D

Track I, rung I4. In hybrid (coupled-physics) imaging an electromagnetic contrast `q` is probed
by two prescribed fields `u₁, u₂` while a focused acoustic wave `w` perturbs the medium,
`q ↦ (1 + ε w) q`. To first order in `ε` the perturbation of the electromagnetic boundary
bilinear form is the interior integral `∫ w q u₁ u₂` (Alessandrini's identity), so the acoustic
modulation converts boundary data into the **internal data** `H = q u₁ u₂`.

## Main results

1. **Internal data from acoustic modulation (`hasDerivAt_modulation_of_hasFDerivAt`,
   `hasDerivAt_modulatedFunctional`, `modulationData_eq`)**: for any boundary functional `Λ`
   differentiable at `q` whose derivative in direction `w q` is the Alessandrini integral,
   `d/dε Λ(q + ε w q)|_{ε=0} = ∫ w H`; in the first-order model `∫ (1 + ε w) H` this holds
   exactly, at every `ε`.
2. **The modulations determine the internal data (`internalData_ae_eq_of_modulationData_eq`,
   `modulationData_fourierMode`, `internalData_eq_fourierInv_modulationData`)**: equal
   modulation data for all smooth compactly supported `w` force `H = H'` a.e.; plane-wave
   modulations `w_ξ(x) = e^{-2πi⟨x, ξ⟩}` give exactly the Fourier transform `𝓕 H (ξ)`, and `H`
   is the inverse Fourier transform of the modulation data when `H` is continuous with
   integrable `𝓕 H`.
3. **Algebraic uncoupling (`uncouple`, `uncouple_internalData`)**: `q = H / (u₁ u₂)` wherever
   the probing fields do not vanish.
4. **Non-vanishing probing fields (`cgo`, `planeWave`, `coordLaplacian_cgo`,
   `cgo_helmholtz`, `planeWave_helmholtz`, `norm_cgo`, `cgoPair`)**: the complex exponentials
   `e^{ζ·x}`, `ζ ∈ ℂ³`, never vanish and solve `Δu + k²u = 0` exactly when `ζ·ζ = -k²`
   (`Δ` taken as the sum of second coordinate-line derivatives). Plane waves `e^{ik⟨θ,x⟩}`,
   `‖θ‖ = 1`, are the case `ζ = ikθ`. For every `s` the explicit pair
   `ζ± = (±s, i√(s² + k²), 0)` gives two Helmholtz CGO solutions growing like `e^{±s x₀}` whose
   product has modulus one.
5. **Lipschitz interior stability (`norm_uncouple_sub_le`, `eLpNorm_uncouple_sub_le`,
   `norm_uncouple_sub_eq_of_norm_eq_one`, `norm_uncouple_noisy_sub_le`,
   `norm_uncouple_field_error`)**: if `m ≤ |u₁ u₂|` then
   `|q' - q| ≤ |H' - H| / m` pointwise and in every `L^p`; with plane waves or the CGO pair the
   uncoupling is an isometry; noisy internal data `‖H^δ - H‖ ≤ δ` give `‖q^δ - q‖ ≤ δ / m`;
   the error from using wrong fields is `|q| |u₁u₂ - v₁v₂| / |v₁v₂|`.
6. **Headline (`coupledAE_tomography3D`)** with the CGO pair at any `s`, and a nonzero witness
   (`coupledAE_witness`): the unit-ball indicator is recovered exactly and its modulation data
   differ from those of `q = 0`.

## Scope

The probing fields `u₁, u₂` are **known**: they are the prescribed illuminations (plane waves or
CGO solutions of the background equation), as in the linearized / Born-level coupled-physics
model. The case where `u₁, u₂` are total fields depending on `q` through a forward solve is NOT
ATTACKED here. The link from the full electromagnetic boundary map to `Λ` is taken as the
hypothesis `HasFDerivAt Λ D q` with `D (w q) = ∫ w H` (Alessandrini's identity), not derived
from a PDE solution operator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D

open MeasureTheory Complex
open scoped ContDiff FourierTransform InnerProductSpace

/-! ### Section 1: Internal data from acoustic modulation -/

section Modulation

variable {V : Type*} [MeasurableSpace V]

/-- **Internal data** `H = q u₁ u₂` of the electromagnetic contrast `q` probed by `u₁, u₂`. -/
def internalData (q u₁ u₂ : V → ℂ) : V → ℂ := fun x => q x * u₁ x * u₂ x

/-- First-order model of the boundary bilinear form after the acoustic modulation
`q ↦ (1 + ε w) q`: `∫ (1 + ε w) q u₁ u₂`. -/
def modulatedFunctional (μ : Measure V) (q u₁ u₂ : V → ℂ) (w : V → ℂ) (ε : ℝ) : ℂ :=
  ∫ x, (1 + (ε : ℂ) * w x) * internalData q u₁ u₂ x ∂μ

/-- **Modulation data**: the `ε`-derivative at `ε = 0` of the modulated boundary form. -/
def modulationData (μ : Measure V) (q u₁ u₂ : V → ℂ) (w : V → ℂ) : ℂ :=
  deriv (modulatedFunctional μ q u₁ u₂ w) 0

/-- **Chain rule for acoustic modulation**: for any boundary functional `Λ` on a real normed
space of contrasts, differentiable at `q`, the modulation `q + ε m` has `ε`-derivative `D m`. -/
theorem hasDerivAt_modulation_of_hasFDerivAt {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {Λ : Q → ℂ} {D : Q →L[ℝ] ℂ} {q m : Q} (hΛ : HasFDerivAt Λ D q) :
    HasDerivAt (fun ε : ℝ => Λ (q + ε • m)) (D m) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => q + ε • m) ((1 : ℝ) • m) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add q
  have hΛ' : HasFDerivAt Λ D (q + (0 : ℝ) • m) := by simpa using hΛ
  convert hΛ'.comp_hasDerivAt (0 : ℝ) hl using 1
  · rfl
  · rw [one_smul]

/-- **Alessandrini form of the modulation data**: if the derivative of the boundary functional
in the direction of the modulated contrast `m = w q` is `∫ w H` (Alessandrini's identity), the
acoustic modulation measures `∫ w H`. -/
theorem hasDerivAt_modulation_alessandrini {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {Λ : Q → ℂ} {D : Q →L[ℝ] ℂ} {q m : Q} (μ : Measure V)
    (H w : V → ℂ) (hΛ : HasFDerivAt Λ D q) (hD : D m = ∫ x, w x * H x ∂μ) :
    HasDerivAt (fun ε : ℝ => Λ (q + ε • m)) (∫ x, w x * H x ∂μ) 0 := by
  rw [← hD]
  exact hasDerivAt_modulation_of_hasFDerivAt hΛ

/-- The first-order modulated functional is affine in `ε`. -/
theorem modulatedFunctional_eq {μ : Measure V} {q u₁ u₂ w : V → ℂ}
    (hH : Integrable (internalData q u₁ u₂) μ)
    (hwH : Integrable (fun x => w x * internalData q u₁ u₂ x) μ) (ε : ℝ) :
    modulatedFunctional μ q u₁ u₂ w ε =
      (∫ x, internalData q u₁ u₂ x ∂μ) + (ε : ℂ) * ∫ x, w x * internalData q u₁ u₂ x ∂μ := by
  unfold modulatedFunctional
  have h : (fun x => (1 + (ε : ℂ) * w x) * internalData q u₁ u₂ x) =
      fun x => internalData q u₁ u₂ x + (ε : ℂ) * (w x * internalData q u₁ u₂ x) := by
    funext x; ring
  rw [h, integral_add hH (hwH.const_mul _), integral_const_mul]

/-- **The acoustic modulation measures `∫ w H` at every `ε`.** -/
theorem hasDerivAt_modulatedFunctional {μ : Measure V} {q u₁ u₂ w : V → ℂ}
    (hH : Integrable (internalData q u₁ u₂) μ)
    (hwH : Integrable (fun x => w x * internalData q u₁ u₂ x) μ) (ε : ℝ) :
    HasDerivAt (modulatedFunctional μ q u₁ u₂ w)
      (∫ x, w x * internalData q u₁ u₂ x ∂μ) ε := by
  have h : modulatedFunctional μ q u₁ u₂ w = fun ε : ℝ =>
      (∫ x, internalData q u₁ u₂ x ∂μ) + (ε : ℂ) * ∫ x, w x * internalData q u₁ u₂ x ∂μ := by
    funext t; exact modulatedFunctional_eq hH hwH t
  rw [h]
  have := ((hasDerivAt_id ε).ofReal_comp).mul_const (∫ x, w x * internalData q u₁ u₂ x ∂μ)
  simpa using this.const_add (∫ x, internalData q u₁ u₂ x ∂μ)

/-- **Modulation data = interior integral of the internal data.** -/
theorem modulationData_eq {μ : Measure V} {q u₁ u₂ w : V → ℂ}
    (hH : Integrable (internalData q u₁ u₂) μ)
    (hwH : Integrable (fun x => w x * internalData q u₁ u₂ x) μ) :
    modulationData μ q u₁ u₂ w = ∫ x, w x * internalData q u₁ u₂ x ∂μ :=
  (hasDerivAt_modulatedFunctional hH hwH 0).deriv

end Modulation

section TestFunctions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- Smooth compactly supported real acoustic modulations make `w H` integrable. -/
theorem integrable_testFunction_mul {μ : Measure V} [IsLocallyFiniteMeasure μ] {H : V → ℂ}
    (hH : Integrable H μ) {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) :
    Integrable (fun x => (g x : ℂ) * H x) μ := by
  have := hH.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
  simpa [Complex.real_smul] using this

/-- **Smooth compactly supported acoustic modulations determine the internal data a.e.** -/
theorem internalData_ae_eq_of_modulationData_eq [FiniteDimensional ℝ V] {μ : Measure V}
    [IsLocallyFiniteMeasure μ]
    {q u₁ u₂ q' u₁' u₂' : V → ℂ}
    (hH : Integrable (internalData q u₁ u₂) μ) (hH' : Integrable (internalData q' u₁' u₂') μ)
    (hdata : ∀ g : V → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      modulationData μ q u₁ u₂ (fun x => (g x : ℂ)) =
        modulationData μ q' u₁' u₂' (fun x => (g x : ℂ))) :
    ∀ᵐ x ∂μ, internalData q u₁ u₂ x = internalData q' u₁' u₂' x := by
  refine ae_eq_of_integral_contDiff_smul_eq hH.locallyIntegrable hH'.locallyIntegrable ?_
  intro g hg hgs
  have h := hdata g hg hgs
  rw [modulationData_eq hH (integrable_testFunction_mul hH hg hgs),
    modulationData_eq hH' (integrable_testFunction_mul hH' hg hgs)] at h
  simpa [Complex.real_smul] using h

/-- The plane-wave acoustic modulation `w_ξ(x) = e^{-2πi⟨x, ξ⟩}`. -/
def fourierMode (ξ : V) (x : V) : ℂ := (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)

omit [MeasurableSpace V] [BorelSpace V] in
theorem norm_fourierMode (ξ x : V) : ‖fourierMode ξ x‖ = 1 := by
  simp [fourierMode]

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_fourierMode (ξ : V) : Continuous (fourierMode ξ) := by
  unfold fourierMode
  fun_prop

variable [FiniteDimensional ℝ V]

/-- **Plane-wave modulations measure the Fourier transform of the internal data.** -/
theorem modulationData_fourierMode {q u₁ u₂ : V → ℂ}
    (hH : Integrable (internalData q u₁ u₂)) (ξ : V) :
    modulationData volume q u₁ u₂ (fourierMode ξ) = 𝓕 (internalData q u₁ u₂) ξ := by
  have hwH : Integrable (fun x => fourierMode ξ x * internalData q u₁ u₂ x) := by
    exact hH.bdd_mul (c := 1) (continuous_fourierMode ξ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_fourierMode ξ x).le)
  rw [modulationData_eq hH hwH, Real.fourier_eq]
  simp [fourierMode, Circle.smul_def]

/-- **Fourier inversion of the modulation data recovers the internal data.** -/
theorem internalData_eq_fourierInv_modulationData {q u₁ u₂ : V → ℂ}
    (hc : Continuous (internalData q u₁ u₂)) (hH : Integrable (internalData q u₁ u₂))
    (hF : Integrable (𝓕 (internalData q u₁ u₂))) :
    internalData q u₁ u₂ = 𝓕⁻ (fun ξ => modulationData volume q u₁ u₂ (fourierMode ξ)) := by
  have h : (fun ξ => modulationData volume q u₁ u₂ (fourierMode ξ)) =
      𝓕 (internalData q u₁ u₂) := by
    funext ξ; exact modulationData_fourierMode hH ξ
  rw [h, hc.fourierInv_fourier_eq hH hF]

end TestFunctions

/-! ### Section 2: Algebraic uncoupling and Lipschitz interior stability -/

section Uncoupling

variable {V : Type*}

/-- **Algebraic uncoupling**: `q = H / (u₁ u₂)`. -/
def uncouple (H u₁ u₂ : V → ℂ) : V → ℂ := fun x => H x / (u₁ x * u₂ x)

/-- **Uncoupling recovers the contrast** wherever the probing fields do not vanish. -/
theorem uncouple_internalData {q u₁ u₂ : V → ℂ} {x : V} (h : u₁ x * u₂ x ≠ 0) :
    uncouple (internalData q u₁ u₂) u₁ u₂ x = q x := by
  simp only [uncouple, internalData]
  rw [mul_assoc]
  exact mul_div_cancel_right₀ (q x) h

/-- **Pointwise Lipschitz stability of the uncoupling** with constant `1 / m`. -/
theorem norm_uncouple_sub_le {H H' u₁ u₂ : V → ℂ} {x : V} {m : ℝ} (hm : 0 < m)
    (h : m ≤ ‖u₁ x * u₂ x‖) :
    ‖uncouple H' u₁ u₂ x - uncouple H u₁ u₂ x‖ ≤ ‖H' x - H x‖ / m := by
  simp only [uncouple]
  rw [← sub_div, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hm h

/-- **Isometric uncoupling** for unit-modulus probing products (plane waves, CGO pairs). -/
theorem norm_uncouple_sub_eq_of_norm_eq_one {H H' u₁ u₂ : V → ℂ} {x : V}
    (h : ‖u₁ x * u₂ x‖ = 1) :
    ‖uncouple H' u₁ u₂ x - uncouple H u₁ u₂ x‖ = ‖H' x - H x‖ := by
  simp only [uncouple]
  rw [← sub_div, norm_div, h, div_one]

/-- **Lipschitz interior stability of the contrast**: `|q' - q| ≤ |H' - H| / m`. -/
theorem norm_contrast_sub_le {q q' u₁ u₂ : V → ℂ} {x : V} {m : ℝ} (hm : 0 < m)
    (h : m ≤ ‖u₁ x * u₂ x‖) :
    ‖q' x - q x‖ ≤ ‖internalData q' u₁ u₂ x - internalData q u₁ u₂ x‖ / m := by
  have hne : u₁ x * u₂ x ≠ 0 := norm_pos_iff.mp (hm.trans_le h)
  have := norm_uncouple_sub_le (H := internalData q u₁ u₂) (H' := internalData q' u₁ u₂) hm h
  rwa [uncouple_internalData hne, uncouple_internalData hne] at this

/-- **Noisy internal data**: `‖H^δ - H‖ ≤ δ` gives `‖q^δ - q‖ ≤ δ / m` for `q^δ = H^δ/(u₁u₂)`. -/
theorem norm_uncouple_noisy_sub_le {q u₁ u₂ Hδ : V → ℂ} {x : V} {m δ : ℝ} (hm : 0 < m)
    (h : m ≤ ‖u₁ x * u₂ x‖) (hδ : ‖Hδ x - internalData q u₁ u₂ x‖ ≤ δ) :
    ‖uncouple Hδ u₁ u₂ x - q x‖ ≤ δ / m := by
  have hne : u₁ x * u₂ x ≠ 0 := norm_pos_iff.mp (hm.trans_le h)
  have := norm_uncouple_sub_le (H := internalData q u₁ u₂) (H' := Hδ) hm h
  rw [uncouple_internalData hne] at this
  exact this.trans (div_le_div_of_nonneg_right hδ hm.le)

/-- **Error from mis-specified probing fields**: uncoupling with `v₁, v₂` instead of `u₁, u₂`
errs by exactly `|q| |u₁u₂ - v₁v₂| / |v₁v₂|`. -/
theorem norm_uncouple_field_error {q u₁ u₂ v₁ v₂ : V → ℂ} {x : V} (hv : v₁ x * v₂ x ≠ 0) :
    ‖uncouple (internalData q u₁ u₂) v₁ v₂ x - q x‖ =
      ‖q x‖ * ‖u₁ x * u₂ x - v₁ x * v₂ x‖ / ‖v₁ x * v₂ x‖ := by
  have h : uncouple (internalData q u₁ u₂) v₁ v₂ x - q x =
      q x * (u₁ x * u₂ x - v₁ x * v₂ x) / (v₁ x * v₂ x) := by
    simp only [uncouple, internalData]
    rw [eq_div_iff hv, sub_mul, div_mul_cancel₀ _ hv]
    ring
  rw [h, norm_div, norm_mul]

/-- **`L^p` Lipschitz interior stability** (any `p`, any measure): if `m ≤ |u₁u₂|` a.e. then
`‖q' - q‖_p ≤ m⁻¹ ‖H' - H‖_p`. -/
theorem eLpNorm_contrast_sub_le [MeasurableSpace V] {μ : Measure V} {q q' u₁ u₂ : V → ℂ}
    {m : ℝ} (hm : 0 < m) (hlow : ∀ᵐ x ∂μ, m ≤ ‖u₁ x * u₂ x‖)
    (hmeas : AEStronglyMeasurable (fun x => q' x - q x) μ) (p : ENNReal) :
    eLpNorm (fun x => q' x - q x) p μ ≤
      ENNReal.ofReal m⁻¹ *
        eLpNorm (fun x => internalData q' u₁ u₂ x - internalData q u₁ u₂ x) p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas ?_ p
  filter_upwards [hlow] with x hx
  rw [← div_eq_inv_mul]
  exact norm_contrast_sub_le hm hx

end Uncoupling

/-! ### Section 3: Non-vanishing probing fields in `ℝ³`: CGO solutions and plane waves -/

/-- Euclidean `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Complex exponential (CGO) field** `e^{ζ·x}`, `ζ ∈ ℂ³`. -/
def cgo (ζ : Fin 3 → ℂ) (x : E3) : ℂ := Complex.exp (∑ j, ζ j * (x j : ℂ))

theorem cgo_ne_zero (ζ : Fin 3 → ℂ) (x : E3) : cgo ζ x ≠ 0 := Complex.exp_ne_zero _

theorem continuous_cgo (ζ : Fin 3 → ℂ) : Continuous (cgo ζ) := by
  unfold cgo
  fun_prop

/-- `|e^{ζ·x}| = e^{Re ζ · x}`. -/
theorem norm_cgo (ζ : Fin 3 → ℂ) (x : E3) :
    ‖cgo ζ x‖ = Real.exp (∑ j, (ζ j).re * x j) := by
  simp [cgo, Complex.norm_exp, Complex.re_sum]

theorem cgo_mul (ζ₁ ζ₂ : Fin 3 → ℂ) (x : E3) : cgo ζ₁ x * cgo ζ₂ x = cgo (ζ₁ + ζ₂) x := by
  simp only [cgo, ← Complex.exp_add, ← Finset.sum_add_distrib, Pi.add_apply, add_mul]

/-- **Coordinate Laplacian**: the sum of the second derivatives along the three coordinate
lines through `x`. -/
def coordLaplacian (u : E3 → ℂ) (x : E3) : ℂ :=
  ∑ j, deriv (deriv fun t : ℝ => u (x + t • EuclideanSpace.single j (1 : ℝ))) 0

theorem cgo_line (ζ : Fin 3 → ℂ) (x : E3) (j : Fin 3) (t : ℝ) :
    cgo ζ (x + t • EuclideanSpace.single j (1 : ℝ)) =
      Complex.exp ((∑ i, ζ i * (x i : ℂ)) + (t : ℂ) * ζ j) := by
  unfold cgo
  congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, mul_add, Finset.sum_add_distrib, add_right_inj]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [EuclideanSpace.single, hi]) (by simp)]
  simp [EuclideanSpace.single, mul_comm]

theorem deriv_deriv_exp_affine (a b : ℂ) :
    deriv (deriv fun t : ℝ => Complex.exp (a + (t : ℂ) * b)) 0 = b ^ 2 * Complex.exp a := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (a + (t : ℂ) * b))
      (Complex.exp (a + (t : ℂ) * b) * b) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const b).const_add a
    exact hl.cexp
  have hd : deriv (fun t : ℝ => Complex.exp (a + (t : ℂ) * b)) =
      fun t : ℝ => Complex.exp (a + (t : ℂ) * b) * b := by
    funext t; exact (h1 t).deriv
  rw [hd, ((h1 0).mul_const b).deriv]
  simp
  ring

/-- **`Δ e^{ζ·x} = (ζ·ζ) e^{ζ·x}`.** -/
theorem coordLaplacian_cgo (ζ : Fin 3 → ℂ) (x : E3) :
    coordLaplacian (cgo ζ) x = (∑ j, ζ j ^ 2) * cgo ζ x := by
  unfold coordLaplacian
  simp_rw [cgo_line, deriv_deriv_exp_affine, Finset.sum_mul]
  rfl

/-- **CGO Helmholtz solutions**: `e^{ζ·x}` solves `Δu + k²u = 0` when `ζ·ζ = -k²`. -/
theorem cgo_helmholtz {ζ : Fin 3 → ℂ} {k : ℝ} (h : ∑ j, ζ j ^ 2 = -(k : ℂ) ^ 2) (x : E3) :
    coordLaplacian (cgo ζ) x + (k : ℂ) ^ 2 * cgo ζ x = 0 := by
  rw [coordLaplacian_cgo, h]
  ring

/-- **Plane wave** `e^{ik⟨θ, x⟩}`. -/
def planeWave (k : ℝ) (θ x : E3) : ℂ := Complex.exp (Complex.I * ((k * ⟪θ, x⟫_ℝ : ℝ) : ℂ))

theorem norm_planeWave (k : ℝ) (θ x : E3) : ‖planeWave k θ x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- Plane waves are the CGO fields with `ζ = ikθ`. -/
theorem planeWave_eq_cgo (k : ℝ) (θ : E3) :
    planeWave k θ = cgo (fun j => Complex.I * (k : ℂ) * (θ j : ℂ)) := by
  funext x
  simp only [planeWave, cgo]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, ofReal_sum,
    ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Plane waves solve the Helmholtz equation** `Δu + k²u = 0` for `‖θ‖ = 1`. -/
theorem planeWave_helmholtz (k : ℝ) {θ : E3} (hθ : ‖θ‖ = 1) (x : E3) :
    coordLaplacian (planeWave k θ) x + (k : ℂ) ^ 2 * planeWave k θ x = 0 := by
  rw [planeWave_eq_cgo]
  refine cgo_helmholtz ?_ x
  have hs : ∑ j, (θ j) ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq θ
    rw [hθ] at this
    have h2 : (1 : ℝ) = ∑ j, ‖θ j‖ ^ 2 := by
      have := congrArg (· ^ 2) this
      simp only [one_pow] at this
      rw [this, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm
  have hs' : ∑ j, ((θ j : ℂ)) ^ 2 = 1 := by exact_mod_cast hs
  simp_rw [mul_pow, Complex.I_sq, ← Finset.mul_sum, hs']
  ring

/-- **Explicit complementary CGO pair** `ζ± = (±s, i√(s² + k²), 0)`. -/
def cgoPair (k s : ℝ) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (![(s : ℂ), Complex.I * (Real.sqrt (s ^ 2 + k ^ 2) : ℂ), 0],
   ![-(s : ℂ), Complex.I * (Real.sqrt (s ^ 2 + k ^ 2) : ℂ), 0])

theorem sqrt_sq_add_sq (k s : ℝ) :
    ((Real.sqrt (s ^ 2 + k ^ 2) : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 + (k : ℂ) ^ 2 := by
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg k))
  exact_mod_cast h

theorem cgoPair_fst_helmholtz (k s : ℝ) (x : E3) :
    coordLaplacian (cgo (cgoPair k s).1) x + (k : ℂ) ^ 2 * cgo (cgoPair k s).1 x = 0 := by
  refine cgo_helmholtz ?_ x
  simp only [cgoPair, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [mul_pow, Complex.I_sq, sqrt_sq_add_sq]
  ring

theorem cgoPair_snd_helmholtz (k s : ℝ) (x : E3) :
    coordLaplacian (cgo (cgoPair k s).2) x + (k : ℂ) ^ 2 * cgo (cgoPair k s).2 x = 0 := by
  refine cgo_helmholtz ?_ x
  simp only [cgoPair, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [mul_pow, Complex.I_sq, sqrt_sq_add_sq]
  ring

/-- The first CGO field grows like `e^{s x₀}` (and the second decays like `e^{-s x₀}`). -/
theorem norm_cgoPair_fst (k s : ℝ) (x : E3) :
    ‖cgo (cgoPair k s).1 x‖ = Real.exp (s * x 0) := by
  rw [norm_cgo]
  simp [cgoPair, Fin.sum_univ_three]

theorem norm_cgoPair_snd (k s : ℝ) (x : E3) :
    ‖cgo (cgoPair k s).2 x‖ = Real.exp (-(s * x 0)) := by
  rw [norm_cgo]
  simp [cgoPair, Fin.sum_univ_three]

/-- **The CGO pair has a unit-modulus product**, so the uncoupling is isometric. -/
theorem norm_cgoPair_mul (k s : ℝ) (x : E3) :
    ‖cgo (cgoPair k s).1 x * cgo (cgoPair k s).2 x‖ = 1 := by
  rw [norm_mul, norm_cgoPair_fst, norm_cgoPair_snd, ← Real.exp_add]
  simp

/-! ### Section 4: Headline and witness -/

theorem integrable_internalData {μ : Measure E3} {q u₁ u₂ : E3 → ℂ} {c : ℝ}
    (hq : Integrable q μ) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hb : ∀ x, ‖u₁ x * u₂ x‖ ≤ c) : Integrable (internalData q u₁ u₂) μ := by
  have h : internalData q u₁ u₂ = fun x => q x * (u₁ x * u₂ x) := by
    funext x; simp only [internalData, mul_assoc]
  rw [h]
  exact hq.mul_bdd (hu₁.mul hu₂).aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- **Coupled acoustic–electromagnetic tomography in `ℝ³`** with the explicit CGO pair at any
`s` (both fields solve `Δu + k²u = 0`):
1. smooth compactly supported acoustic modulations measure `∫ w q u₁ u₂`;
2. these data determine `q` a.e.;
3. `q` is recovered pointwise in closed form `q = H / (u₁ u₂)`;
4. the recovery is an isometry, pointwise and in every `L^p`. -/
theorem coupledAE_tomography3D (k s : ℝ) {q q' : E3 → ℂ} (hq : Integrable q)
    (hq' : Integrable q') :
    (∀ x, coordLaplacian (cgo (cgoPair k s).1) x + (k : ℂ) ^ 2 * cgo (cgoPair k s).1 x = 0) ∧
    (∀ x, coordLaplacian (cgo (cgoPair k s).2) x + (k : ℂ) ^ 2 * cgo (cgoPair k s).2 x = 0) ∧
    (∀ g : E3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      modulationData volume q (cgo (cgoPair k s).1) (cgo (cgoPair k s).2)
          (fun x => (g x : ℂ)) =
        ∫ x, (g x : ℂ) * internalData q (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x) ∧
    ((∀ g : E3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      modulationData volume q (cgo (cgoPair k s).1) (cgo (cgoPair k s).2)
          (fun x => (g x : ℂ)) =
        modulationData volume q' (cgo (cgoPair k s).1) (cgo (cgoPair k s).2)
          (fun x => (g x : ℂ))) → ∀ᵐ x, q x = q' x) ∧
    (∀ x, uncouple (internalData q (cgo (cgoPair k s).1) (cgo (cgoPair k s).2))
      (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x = q x) ∧
    (∀ x, ‖q' x - q x‖ =
      ‖internalData q' (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x -
        internalData q (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x‖) ∧
    (∀ p : ENNReal, eLpNorm (fun x => q' x - q x) p ≤
      eLpNorm (fun x => internalData q' (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x -
        internalData q (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x) p) := by
  set u₁ := cgo (cgoPair k s).1
  set u₂ := cgo (cgoPair k s).2
  have hb : ∀ x, ‖u₁ x * u₂ x‖ ≤ 1 := fun x => (norm_cgoPair_mul k s x).le
  have hne : ∀ x, u₁ x * u₂ x ≠ 0 := fun x => mul_ne_zero (cgo_ne_zero _ x) (cgo_ne_zero _ x)
  have hH := integrable_internalData hq (continuous_cgo _) (continuous_cgo _) hb
  have hH' := integrable_internalData hq' (continuous_cgo _) (continuous_cgo _) hb
  refine ⟨cgoPair_fst_helmholtz k s, cgoPair_snd_helmholtz k s, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg hgs
    exact modulationData_eq hH (integrable_testFunction_mul hH hg hgs)
  · intro hdata
    filter_upwards [internalData_ae_eq_of_modulationData_eq hH hH' hdata] with x hx
    have hx' : internalData q u₁ u₂ x = internalData q' u₁ u₂ x := hx
    rw [← uncouple_internalData (q := q) (hne x), ← uncouple_internalData (q := q') (hne x)]
    simp only [uncouple]
    rw [hx']
  · intro x
    exact uncouple_internalData (hne x)
  · intro x
    have := norm_uncouple_sub_eq_of_norm_eq_one (H := internalData q u₁ u₂)
      (H' := internalData q' u₁ u₂) (norm_cgoPair_mul k s x)
    rwa [uncouple_internalData (hne x), uncouple_internalData (hne x)] at this
  · intro p
    have h := eLpNorm_contrast_sub_le (μ := volume) (q := q) (q' := q') (u₁ := u₁) (u₂ := u₂)
      one_pos (Filter.Eventually.of_forall fun x => (norm_cgoPair_mul k s x).ge)
      (hq'.aestronglyMeasurable.sub hq.aestronglyMeasurable) p
    simpa using h

/-- The unit-ball indicator contrast. -/
def ballContrast : E3 → ℂ := (Metric.ball (0 : E3) 1).indicator fun _ => (1 : ℂ)

theorem integrable_ballContrast : Integrable ballContrast := by
  unfold ballContrast
  exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

theorem not_ballContrast_ae_eq_zero : ¬ (∀ᵐ x, ballContrast x = (0 : E3 → ℂ) x) := by
  intro h
  have h0 : volume {x : E3 | ¬ ballContrast x = 0} = 0 := by
    simpa using (ae_iff.mp h)
  have hsub : Metric.ball (0 : E3) 1 ⊆ {x | ¬ ballContrast x = 0} := by
    intro x hx
    change ¬ ballContrast x = 0
    rw [ballContrast, Set.indicator_of_mem hx]
    exact one_ne_zero
  have := measure_mono_null hsub h0
  exact (Metric.measure_ball_pos volume (0 : E3) one_pos).ne' this

/-- **Nonzero witness**: for the unit-ball contrast probed by the CGO pair at any `s`, the
internal data are nonzero, the closed form recovers the contrast exactly, and some smooth
compactly supported acoustic modulation separates it from the zero contrast. -/
theorem coupledAE_witness (k s : ℝ) :
    internalData ballContrast (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) 0 ≠ 0 ∧
    (∀ x, uncouple (internalData ballContrast (cgo (cgoPair k s).1) (cgo (cgoPair k s).2))
      (cgo (cgoPair k s).1) (cgo (cgoPair k s).2) x = ballContrast x) ∧
    ∃ g : E3 → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      modulationData volume ballContrast (cgo (cgoPair k s).1) (cgo (cgoPair k s).2)
          (fun x => (g x : ℂ)) ≠
        modulationData volume (0 : E3 → ℂ) (cgo (cgoPair k s).1) (cgo (cgoPair k s).2)
          (fun x => (g x : ℂ)) := by
  have hT := coupledAE_tomography3D k s integrable_ballContrast (integrable_zero E3 ℂ volume)
  refine ⟨?_, hT.2.2.2.2.1, ?_⟩
  · simp only [internalData, ballContrast, Set.indicator_of_mem (Metric.mem_ball_self one_pos)]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (cgo_ne_zero _ _)) (cgo_ne_zero _ _)
  · by_contra hcon
    exact not_ballContrast_ae_eq_zero (hT.2.2.2.1 fun g hg hgs =>
      Classical.byContradiction fun hne => hcon ⟨g, hg, hgs, hne⟩)

end MathlibExt.Analysis.Scattering.CoupledAcousticElectromagneticTomography3D
