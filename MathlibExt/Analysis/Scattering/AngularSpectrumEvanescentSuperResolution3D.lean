/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Angular-spectrum propagation, the Abbe barrier and evanescent super-resolution

Planar angular-spectrum (Weyl) propagation above a source plane, the Abbe barrier `k` and
near-field evanescent super-resolution. The transverse space is a real inner-product space `V`
(`V = ℝ²` is the 3D problem; `Plane` below). The Fourier convention is Mathlib's,
`𝓕 f(ξ) = ∫ e^{-2πi⟪x,ξ⟫} f(x) dx`, so the plane wave `e^{2πi⟪ξ,x⟫}` has transverse angular
wavenumber `q(ξ) = 2π‖ξ‖` (`transWave`).

## Main results

* Propagator `propagator k z ξ = exp(i z κ(ξ))` with `κ = √(k²-q²)` for `q ≤ k` and
  `κ = i√(q²-k²)` for `q > k` (one formula, `axialWave`): `axialWave_sq` (`κ² = k² - q²`),
  `norm_propagator` (`|P_z| = e^{-z√(q²-k²)}`: modulus one on the pass band, decay off it),
  `propagator_add` (group law), `hasDerivAt_deriv_propagator` (`∂_z² P = (q²-k²) P`).
* Helmholtz: `mode_helmholtz` (every mode, propagating or evanescent, on all of `V × ℝ`),
  `wave_helmholtz` (finite superpositions) and `field_helmholtz` (the field
  `∫ a(ξ) e^{2πi⟪ξ,x⟫} P_z(ξ) dξ` of any spectrum with `(1+‖ξ‖)² a ∈ L¹`, on `{z > 0}`, with
  derivatives taken under the integral). `Δ_⊥` is the sum of second derivatives along an
  arbitrary orthonormal basis.
* `L²` theory: `propL2` (`f ↦ 𝓕⁻¹(P_z 𝓕 f)`, `z ≥ 0`), `propL2_add`, `propL2_zero`,
  `norm_propL2_sub_le` (contraction), `norm_sq_propL2` (energy identity) and the **Abbe energy
  limit** `abbe_energy_limit`: `‖P_z f‖² → ∫_{2π‖ξ‖ ≤ k} |𝓕f|²` as `z → ∞`.
* Super-resolution with pointwise noise `‖e‖ ≤ δ` on near-field data `g = P_z F + e`:
  `le_keff_iff` (the frequencies clearing the noise floor `δ e^{z√(q²-k²)} ≤ E` are exactly
  `2π‖ξ‖ ≤ k_eff = √(k² + (log(E/δ)/z)²)`), `lt_keff` (`k_eff > k`), `keff_le`
  (`k_eff ≤ k + log(E/δ)/z`), `cutoffRecon_error_le` (accuracy `E` on the whole `k_eff` disc),
  `integral_norm_sq_cutoffRecon_sub_le` (`L²` error), `norm_tikhonovRecon_sub_le` (Tikhonov).
* Minimax: `two_point_lower_bound` (a deterministic Le Cam two-point witness: for ANY
  reconstruction map the worst-case error at `ξ₀` is `≥ min(E, δ e^{z√(q²-k²)})/2`),
  `thresholdRecon_error_le` (matching upper bound `min(E, δ e^{z√(q²-k²)})`), `minimax_pointwise`
  and `no_resolution_beyond_keff` (error `≥ E/2` beyond `k_eff`: resolution is logarithmic in
  `E/δ`).
* `angularSpectrumEvanescentSuperResolution3D`: the capstone for `V = ℝ²`.

Incumbents on `main`. `MandacheLogStabilityOptimalityND` has the abstract two-point bound
`leCam_two_point_minimax_lower_bound` (the triangle-inequality step of `two_point_lower_bound`;
not imported here because that module pulls in the CGO/Alessandrini stack) and single evanescent
Helmholtz waves in `ℝᵈ` for boundary-probe ill-posedness (`evanescentHelmholtzWaveND`). This file
adds the propagator in the beam variable `z`, its `L²` semigroup and Abbe limit, superpositions,
the `k_eff` reconstructions and the matching upper bound.

Scope. The noise and object classes of the minimax statements are pointwise (sup-norm) classes on
the spectrum; the lower bound uses a single-frequency perturbation, which is legitimate in that
class. A Sobolev-ball / `L²`-noise minimax rate is not stated. The real-space Helmholtz statement
is the classical pointwise one for spectra with two finite moments; distributional solutions and
boundary-value uniqueness on `{z > 0}` are not treated.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D

open MeasureTheory Complex Real Filter Topology FourierTransform
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The angular-spectrum propagator -/

/-- Transverse angular wavenumber `q(ξ) = 2π‖ξ‖` of the plane wave `e^{2πi⟪ξ,x⟫}`. -/
def transWave (ξ : V) : ℝ := 2 * π * ‖ξ‖

/-- Axial wavenumber of a propagating mode: `√(k² - q²)` (zero for evanescent modes). -/
def propRate (k : ℝ) (ξ : V) : ℝ := √(k ^ 2 - transWave ξ ^ 2)

/-- Decay rate of an evanescent mode: `√(q² - k²)` (zero for propagating modes). -/
def evanRate (k : ℝ) (ξ : V) : ℝ := √(transWave ξ ^ 2 - k ^ 2)

/-- Complex axial wavenumber `κ = √(k² - q²)`, on the branch with `Im κ ≥ 0`. -/
def axialWave (k : ℝ) (ξ : V) : ℂ := (propRate k ξ : ℂ) + (evanRate k ξ : ℂ) * I

/-- The angular-spectrum (Weyl) propagator `P_z(ξ) = exp(i z κ(ξ))`. -/
def propagator (k z : ℝ) (ξ : V) : ℂ := Complex.exp (I * z * axialWave k ξ)

theorem transWave_nonneg (ξ : V) : 0 ≤ transWave ξ := by
  unfold transWave; positivity

theorem evanRate_eq_zero_iff {k : ℝ} (hk : 0 ≤ k) (ξ : V) :
    evanRate k ξ = 0 ↔ transWave ξ ≤ k := by
  rw [evanRate, Real.sqrt_eq_zero', sub_nonpos]
  exact pow_le_pow_iff_left₀ (transWave_nonneg ξ) hk two_ne_zero

theorem evanRate_pos_iff {k : ℝ} (hk : 0 ≤ k) (ξ : V) :
    0 < evanRate k ξ ↔ k < transWave ξ := by
  rw [evanRate, Real.sqrt_pos, sub_pos]
  exact pow_lt_pow_iff_left₀ hk (transWave_nonneg ξ) two_ne_zero

theorem evanRate_nonneg (k : ℝ) (ξ : V) : 0 ≤ evanRate k ξ := Real.sqrt_nonneg _

theorem propRate_mul_evanRate (k : ℝ) (ξ : V) : propRate k ξ * evanRate k ξ = 0 := by
  rcases le_total (k ^ 2) (transWave ξ ^ 2) with h | h
  · rw [propRate, Real.sqrt_eq_zero'.mpr (by linarith), zero_mul]
  · rw [evanRate, Real.sqrt_eq_zero'.mpr (by linarith), mul_zero]

theorem propRate_sq_sub_evanRate_sq (k : ℝ) (ξ : V) :
    propRate k ξ ^ 2 - evanRate k ξ ^ 2 = k ^ 2 - transWave ξ ^ 2 := by
  rcases le_total (k ^ 2) (transWave ξ ^ 2) with h | h
  · rw [propRate, evanRate, Real.sqrt_eq_zero'.mpr (show k ^ 2 - transWave ξ ^ 2 ≤ 0 by linarith),
      Real.sq_sqrt (show 0 ≤ transWave ξ ^ 2 - k ^ 2 by linarith)]; ring
  · rw [propRate, evanRate, Real.sqrt_eq_zero'.mpr (show transWave ξ ^ 2 - k ^ 2 ≤ 0 by linarith),
      Real.sq_sqrt (show 0 ≤ k ^ 2 - transWave ξ ^ 2 by linarith)]; ring

/-- `κ² = k² - q²` on both branches: the dispersion relation of the Helmholtz equation. -/
theorem axialWave_sq (k : ℝ) (ξ : V) :
    axialWave k ξ ^ 2 = ((k ^ 2 - transWave ξ ^ 2 : ℝ) : ℂ) := by
  have h1 := propRate_mul_evanRate k ξ
  have h2 := propRate_sq_sub_evanRate_sq k ξ
  have hI : I ^ 2 = -1 := I_sq
  rw [axialWave, ← h2]
  have : ((propRate k ξ : ℂ) + (evanRate k ξ : ℂ) * I) ^ 2 =
      (propRate k ξ : ℂ) ^ 2 - (evanRate k ξ : ℂ) ^ 2 +
        2 * ((propRate k ξ * evanRate k ξ : ℝ) : ℂ) * I := by
    push_cast; linear_combination (evanRate k ξ : ℂ) ^ 2 * hI
  rw [this, h1]; push_cast; ring

theorem propagator_eq (k z : ℝ) (ξ : V) :
    propagator k z ξ =
      Complex.exp ((z * propRate k ξ : ℝ) * I) * ((Real.exp (-(z * evanRate k ξ)) : ℝ) : ℂ) := by
  rw [propagator, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; unfold axialWave; push_cast
  linear_combination (z : ℂ) * (evanRate k ξ : ℂ) * I_sq

/-- `|P_z(ξ)| = e^{-z √(q² - k²)}`: modulus one on the propagating disc, exponential decay off
it. -/
theorem norm_propagator (k z : ℝ) (ξ : V) :
    ‖propagator k z ξ‖ = Real.exp (-(z * evanRate k ξ)) := by
  rw [propagator_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_propagator_of_le {k : ℝ} (hk : 0 ≤ k) (z : ℝ) {ξ : V} (hξ : transWave ξ ≤ k) :
    ‖propagator k z ξ‖ = 1 := by
  rw [norm_propagator, (evanRate_eq_zero_iff hk ξ).mpr hξ]; simp

theorem norm_propagator_le_one (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (ξ : V) :
    ‖propagator k z ξ‖ ≤ 1 := by
  rw [norm_propagator, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hz (evanRate_nonneg k ξ)

theorem norm_propagator_lt_one {k : ℝ} (hk : 0 ≤ k) {z : ℝ} (hz : 0 < z) {ξ : V}
    (hξ : k < transWave ξ) : ‖propagator k z ξ‖ < 1 := by
  rw [norm_propagator, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  exact mul_pos hz ((evanRate_pos_iff hk ξ).mpr hξ)

theorem propagator_ne_zero (k z : ℝ) (ξ : V) : propagator k z ξ ≠ 0 := Complex.exp_ne_zero _

/-- Semigroup (in fact group) law `P_{z₁} P_{z₂} = P_{z₁+z₂}`. -/
theorem propagator_add (k z₁ z₂ : ℝ) (ξ : V) :
    propagator k (z₁ + z₂) ξ = propagator k z₁ ξ * propagator k z₂ ξ := by
  rw [propagator, propagator, propagator, ← Complex.exp_add]; congr 1; push_cast; ring

theorem propagator_zero (k : ℝ) (ξ : V) : propagator k 0 ξ = 1 := by
  simp [propagator]

theorem continuous_propagator (k z : ℝ) : Continuous (propagator (V := V) k z) := by
  unfold propagator axialWave propRate evanRate transWave; fun_prop

theorem hasDerivAt_propagator (k z : ℝ) (ξ : V) :
    HasDerivAt (fun z ↦ propagator k z ξ) (I * axialWave k ξ * propagator k z ξ) z := by
  have h : HasDerivAt (fun z : ℝ ↦ I * (z : ℂ) * axialWave k ξ) (I * axialWave k ξ) z := by
    have := ((hasDerivAt_id (z : ℂ)).comp_ofReal).const_mul (I * axialWave k ξ)
    convert this using 1
    · ext w; simp; ring
    · simp
  simpa [propagator, mul_comm] using h.cexp

/-- The axial ODE `∂_z² P = -κ² P = (q² - k²) P`. -/
theorem hasDerivAt_deriv_propagator (k z : ℝ) (ξ : V) :
    HasDerivAt (deriv fun z ↦ propagator k z ξ)
      (((transWave ξ ^ 2 - k ^ 2 : ℝ) : ℂ) * propagator k z ξ) z := by
  have hd : deriv (fun z ↦ propagator k z ξ) = fun z ↦ I * axialWave k ξ * propagator k z ξ := by
    ext w; exact (hasDerivAt_propagator k w ξ).deriv
  rw [hd]
  convert (hasDerivAt_propagator k z ξ).const_mul (I * axialWave k ξ) using 1
  have h2 := axialWave_sq k ξ
  have hI : I ^ 2 = -1 := I_sq
  calc ((transWave ξ ^ 2 - k ^ 2 : ℝ) : ℂ) * propagator k z ξ
      = -(axialWave k ξ ^ 2) * propagator k z ξ := by rw [h2]; push_cast; ring
    _ = _ := by linear_combination (-(axialWave k ξ ^ 2 * propagator k z ξ)) * hI

/-! ### The propagator on `L²(V)` and the Abbe energy limit -/

section L2

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `‖f‖² = ∫ ‖f‖²` for `f ∈ L²`. -/
theorem norm_sq_eq_integral (f : Lp (α := V) ℂ 2 volume) :
    ‖f‖ ^ 2 = ∫ ξ, ‖(f : V → ℂ) ξ‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at h
  have h2 : ∫ a, (inner ℂ ((f : V → ℂ) a) ((f : V → ℂ) a)) =
      ∫ a, ((‖(f : V → ℂ) a‖ ^ 2 : ℝ) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun a ↦ by
      simp only; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
  rw [h2, integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by push_cast; exact h.symm)

/-- Hypothesis bundle: `g` is measurable with `‖g‖ ≤ 1` (a contractive Fourier multiplier). -/
structure IsContractive (g : V → ℂ) : Prop where
  measurable : Measurable g
  norm_le : ∀ ξ, ‖g ξ‖ ≤ 1

theorem memLp_contractive_mul {g : V → ℂ} (hg : IsContractive g) (f : Lp (α := V) ℂ 2 volume) :
    MemLp (fun ξ ↦ g ξ * (f : V → ℂ) ξ) 2 volume := by
  refine (Lp.memLp f).mono (hg.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with ξ
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg.norm_le ξ)

/-- Multiplication by a contractive function, as an `L²` function. -/
def mulL2 {g : V → ℂ} (hg : IsContractive g) (f : Lp (α := V) ℂ 2 volume) :
    Lp (α := V) ℂ 2 volume :=
  (memLp_contractive_mul hg f).toLp _

theorem mulL2_coeFn {g : V → ℂ} (hg : IsContractive g) (f : Lp (α := V) ℂ 2 volume) :
    (mulL2 hg f : V → ℂ) =ᵐ[volume] fun ξ ↦ g ξ * (f : V → ℂ) ξ :=
  (memLp_contractive_mul hg f).coeFn_toLp

theorem mulL2_mulL2 {g h m : V → ℂ} (hg : IsContractive g) (hh : IsContractive h)
    (hm : IsContractive m) (hgh : ∀ ξ, m ξ = g ξ * h ξ) (f : Lp (α := V) ℂ 2 volume) :
    mulL2 hg (mulL2 hh f) = mulL2 hm f := by
  apply Lp.ext
  filter_upwards [mulL2_coeFn hg (mulL2 hh f), mulL2_coeFn hh f, mulL2_coeFn hm f] with ξ h1 h2 h3
  rw [h1, h2, h3, hgh, mul_assoc]

theorem mulL2_sub {g : V → ℂ} (hg : IsContractive g) (f f' : Lp (α := V) ℂ 2 volume) :
    mulL2 hg (f - f') = mulL2 hg f - mulL2 hg f' := by
  apply Lp.ext
  filter_upwards [mulL2_coeFn hg (f - f'), mulL2_coeFn hg f, mulL2_coeFn hg f',
    Lp.coeFn_sub f f', Lp.coeFn_sub (mulL2 hg f) (mulL2 hg f')] with ξ h1 h2 h3 h4 h5
  simp only [Pi.sub_apply] at h4 h5 ⊢
  rw [h1, h4, h5, h2, h3, mul_sub]

theorem norm_sq_mulL2 {g : V → ℂ} (hg : IsContractive g) (f : Lp (α := V) ℂ 2 volume) :
    ‖mulL2 hg f‖ ^ 2 = ∫ ξ, ‖g ξ‖ ^ 2 * ‖(f : V → ℂ) ξ‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [mulL2_coeFn hg f] with ξ h
  rw [h, norm_mul, mul_pow]

theorem norm_mulL2_le {g : V → ℂ} (hg : IsContractive g) (f : Lp (α := V) ℂ 2 volume) :
    ‖mulL2 hg f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  filter_upwards [mulL2_coeFn hg f] with ξ h
  rw [h, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg.norm_le ξ)

theorem isContractive_propagator (k : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    IsContractive (propagator (V := V) k z) :=
  ⟨(continuous_propagator k z).measurable, norm_propagator_le_one k hz⟩

variable (V) in
/-- **Angular-spectrum propagator on `L²(V)`** for `z ≥ 0`:
`f ↦ 𝓕⁻¹ (P_z · 𝓕 f)` (the field in the plane at height `z` above the source plane). -/
def propL2 (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (f : Lp (α := V) ℂ 2 volume) : Lp (α := V) ℂ 2 volume :=
  𝓕⁻ (mulL2 (isContractive_propagator k hz) (𝓕 f))

theorem fourier_propL2 (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (f : Lp (α := V) ℂ 2 volume) :
    𝓕 (propL2 V k hz f) = mulL2 (isContractive_propagator k hz) (𝓕 f) :=
  (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _

theorem fourier_propL2_coeFn (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (f : Lp (α := V) ℂ 2 volume) :
    ((𝓕 (propL2 V k hz f) : Lp (α := V) ℂ 2 volume) : V → ℂ) =ᵐ[volume]
      fun ξ ↦ propagator k z ξ * ((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ) ξ := by
  rw [fourier_propL2]; exact mulL2_coeFn _ _

/-- Semigroup law on `L²`: `P_{z₁} ∘ P_{z₂} = P_{z₁ + z₂}` for `z₁, z₂ ≥ 0`. -/
theorem propL2_add (k : ℝ) {z₁ z₂ : ℝ} (h₁ : 0 ≤ z₁) (h₂ : 0 ≤ z₂)
    (f : Lp (α := V) ℂ 2 volume) :
    propL2 V k h₁ (propL2 V k h₂ f) = propL2 V k (add_nonneg h₁ h₂) f := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (propL2 V k h₁ (propL2 V k h₂ f)) = 𝓕 (propL2 V k (add_nonneg h₁ h₂) f)
  rw [fourier_propL2, fourier_propL2, fourier_propL2]
  exact mulL2_mulL2 _ _ _ (fun ξ ↦ propagator_add k z₁ z₂ ξ) _

theorem propL2_zero (k : ℝ) (f : Lp (α := V) ℂ 2 volume) : propL2 V k le_rfl f = f := by
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  change 𝓕 (propL2 V k le_rfl f) = 𝓕 f
  rw [fourier_propL2]
  apply Lp.ext
  filter_upwards [mulL2_coeFn (isContractive_propagator (V := V) k le_rfl) (𝓕 f)] with ξ h
  rw [h, propagator_zero, one_mul]

/-- Energy identity: `‖P_z f‖² = ∫ e^{-2z√(q²-k²)} |𝓕f|²`. -/
theorem norm_sq_propL2 (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (f : Lp (α := V) ℂ 2 volume) :
    ‖propL2 V k hz f‖ ^ 2 =
      ∫ ξ, Real.exp (-(2 * z * evanRate k ξ)) *
        ‖((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq, fourier_propL2, norm_sq_mulL2]
  congr 1; ext ξ
  rw [norm_propagator, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- `L²` contraction (and stability): `‖P_z f - P_z g‖ ≤ ‖f - g‖` for `z ≥ 0`. -/
theorem norm_propL2_sub_le (k : ℝ) {z : ℝ} (hz : 0 ≤ z) (f g : Lp (α := V) ℂ 2 volume) :
    ‖propL2 V k hz f - propL2 V k hz g‖ ≤ ‖f - g‖ := by
  rw [← Lp.norm_fourier_eq, ← Lp.norm_fourier_eq (f - g)]
  have e1 : 𝓕 (propL2 V k hz f - propL2 V k hz g) = 𝓕 (propL2 V k hz f) - 𝓕 (propL2 V k hz g) :=
    (Lp.fourierTransformₗᵢ V ℂ).map_sub _ _
  have e2 : 𝓕 (f - g) = 𝓕 f - 𝓕 g := (Lp.fourierTransformₗᵢ V ℂ).map_sub _ _
  rw [e1, e2, fourier_propL2, fourier_propL2, ← mulL2_sub]
  exact norm_mulL2_le _ _

/-- The propagating disc `{ξ | 2π‖ξ‖ ≤ k}` (the Abbe pass band). -/
def passBand (k : ℝ) : Set V := {ξ | transWave ξ ≤ k}

theorem measurableSet_passBand (k : ℝ) : MeasurableSet (passBand (V := V) k) :=
  measurableSet_le (by unfold transWave; fun_prop) measurable_const

/-- **Abbe energy limit**: `‖P_z f‖² → ∫_{2π‖ξ‖ ≤ k} |𝓕f|²` as `z → ∞`. All evanescent energy is
lost in the far field; the propagating energy is kept exactly. -/
theorem tendsto_norm_sq_propL2 {k : ℝ} (hk : 0 ≤ k) (f : Lp (α := V) ℂ 2 volume) :
    Tendsto (fun z : ℝ ↦ ∫ ξ, Real.exp (-(2 * z * evanRate k ξ)) *
        ‖((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ) ξ‖ ^ 2) atTop
      (𝓝 (∫ ξ in passBand k, ‖((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ) ξ‖ ^ 2)) := by
  set F : V → ℂ := ((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ)
  have hint : Integrable (fun ξ ↦ ‖F ξ‖ ^ 2) := (Lp.memLp (𝓕 f)).integrable_norm_pow two_ne_zero
  rw [← integral_indicator (measurableSet_passBand k)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖F ξ‖ ^ 2) ?_ ?_ hint ?_
  · filter_upwards with z
    refine (Measurable.aestronglyMeasurable ?_).mul hint.aestronglyMeasurable
    unfold evanRate transWave; fun_prop
  · filter_upwards [eventually_ge_atTop 0] with z hz
    filter_upwards with ξ
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_pow, norm_norm]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (by positivity) (evanRate_nonneg k ξ)
  · filter_upwards with ξ
    by_cases hξ : ξ ∈ passBand k
    · rw [Set.indicator_of_mem hξ, (evanRate_eq_zero_iff hk ξ).mpr hξ]
      simp
    · rw [Set.indicator_of_notMem hξ]
      have hpos : 0 < evanRate k ξ := (evanRate_pos_iff hk ξ).mpr (lt_of_not_ge hξ)
      have : Tendsto (fun z : ℝ ↦ Real.exp (-(2 * z * evanRate k ξ))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        refine tendsto_neg_atTop_atBot.comp ?_
        have : Tendsto (fun z : ℝ ↦ z * (2 * evanRate k ξ)) atTop atTop :=
          tendsto_id.atTop_mul_const (by positivity)
        refine this.congr fun z ↦ by ring
      simpa using this.mul_const (‖F ξ‖ ^ 2)

/-- Abbe limit in `L²` form: `‖P_z f‖² → ∫_{passBand} |𝓕f|²`. -/
theorem abbe_energy_limit {k : ℝ} (hk : 0 ≤ k) (f : Lp (α := V) ℂ 2 volume) :
    Tendsto (fun z : ℝ ↦ ‖propL2 V k (le_max_right z 0) f‖ ^ 2) atTop
      (𝓝 (∫ ξ in passBand k, ‖((𝓕 f : Lp (α := V) ℂ 2 volume) : V → ℂ) ξ‖ ^ 2)) := by
  refine (tendsto_norm_sq_propL2 hk f).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with z hz
  rw [norm_sq_propL2, max_eq_left hz]

end L2

/-! ### Near-field super-resolution: the effective cutoff `k_eff` -/

/-- Effective resolution `k_eff(δ, z) = √(k² + (log(E/δ)/z)²)` at noise level `δ`, accuracy `E`
and stand-off distance `z`. -/
def keff (k z E δ : ℝ) : ℝ := √(k ^ 2 + (Real.log (E / δ) / z) ^ 2)

theorem log_div_nonneg {E δ : ℝ} (hδ : 0 < δ) (hδE : δ ≤ E) : 0 ≤ Real.log (E / δ) :=
  Real.log_nonneg ((one_le_div hδ).mpr hδE)

/-- The frequencies that clear the noise floor are exactly the disc of radius `k_eff`:
`δ e^{z√(q²-k²)} ≤ E ↔ 2π‖ξ‖ ≤ k_eff`. -/
theorem le_keff_iff {k z E δ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (hδE : δ ≤ E) (ξ : V) :
    transWave ξ ≤ keff k z E δ ↔ δ * Real.exp (z * evanRate k ξ) ≤ E := by
  have hL := log_div_nonneg hδ hδE
  have hc : 0 ≤ Real.log (E / δ) / z := div_nonneg hL hz.le
  have h1 : δ * Real.exp (z * evanRate k ξ) ≤ E ↔ evanRate k ξ ≤ Real.log (E / δ) / z := by
    rw [← le_div_iff₀' hδ, ← Real.le_log_iff_exp_le (div_pos (hδ.trans_le hδE) hδ),
      le_div_iff₀ hz, mul_comm]
  rw [h1, keff, Real.le_sqrt (transWave_nonneg ξ), evanRate, Real.sqrt_le_left hc]
  · constructor <;> intro h <;> linarith
  · positivity

theorem lt_keff {k z E δ : ℝ} (hk : 0 ≤ k) (hz : 0 < z) (hδ : 0 < δ) (hδE : δ < E) :
    k < keff k z E δ := by
  have hL : 0 < Real.log (E / δ) := Real.log_pos ((one_lt_div hδ).mpr hδE)
  rw [keff, Real.lt_sqrt hk]
  have : 0 < (Real.log (E / δ) / z) ^ 2 := by positivity
  linarith

/-- The resolution gain is only logarithmic in the signal-to-noise ratio:
`k_eff ≤ k + log(E/δ)/z`. -/
theorem keff_le {k z E δ : ℝ} (hk : 0 ≤ k) (hz : 0 < z) (hδ : 0 < δ) (hδE : δ ≤ E) :
    keff k z E δ ≤ k + Real.log (E / δ) / z := by
  have hc : 0 ≤ Real.log (E / δ) / z := div_nonneg (log_div_nonneg hδ hδE) hz.le
  rw [keff, Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg hk hc]

/-- Cutoff (spectral-division) reconstruction from near-field data `g = P_z F + e`. -/
def cutoffRecon (k z K : ℝ) (g : V → ℂ) (ξ : V) : ℂ :=
  if transWave ξ ≤ K then g ξ / propagator k z ξ else 0

/-- Exact in-band error: `R ξ - F ξ = e ξ / P_z ξ`, so `‖R ξ - F ξ‖ = e^{z√(q²-k²)} ‖e ξ‖`. -/
theorem cutoffRecon_sub_of_le (k z K : ℝ) (F e : V → ℂ) {ξ : V} (hξ : transWave ξ ≤ K) :
    cutoffRecon k z K (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ =
      e ξ / propagator k z ξ := by
  rw [cutoffRecon, ite_eq_left hξ, add_div, mul_div_cancel_left₀ _ (propagator_ne_zero k z ξ)]
  ring

theorem norm_cutoffRecon_sub_of_le (k z K : ℝ) (F e : V → ℂ) {ξ : V} (hξ : transWave ξ ≤ K) :
    ‖cutoffRecon k z K (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ =
      Real.exp (z * evanRate k ξ) * ‖e ξ‖ := by
  rw [cutoffRecon_sub_of_le k z K F e hξ, norm_div, norm_propagator, Real.exp_neg, div_inv_eq_mul,
    mul_comm]

/-- **Near-field super-resolution.** With pointwise noise `‖e‖ ≤ δ`, cutoff at `k_eff` recovers
every frequency in the disc `2π‖ξ‖ ≤ k_eff` to accuracy `E`, including the evanescent band
`k < 2π‖ξ‖ ≤ k_eff` that no far-field method can see. -/
theorem cutoffRecon_error_le {k z E δ : ℝ} (hz : 0 < z) (hδ : 0 < δ) (hδE : δ ≤ E)
    (F e : V → ℂ) (he : ∀ ξ, ‖e ξ‖ ≤ δ) {ξ : V} (hξ : transWave ξ ≤ keff k z E δ) :
    ‖cutoffRecon k z (keff k z E δ) (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ ≤ E := by
  rw [norm_cutoffRecon_sub_of_le k z _ F e hξ]
  calc Real.exp (z * evanRate k ξ) * ‖e ξ‖ ≤ Real.exp (z * evanRate k ξ) * δ :=
        mul_le_mul_of_nonneg_left (he ξ) (Real.exp_pos _).le
    _ = δ * Real.exp (z * evanRate k ξ) := mul_comm _ _
    _ ≤ E := (le_keff_iff hz hδ hδE ξ).mp hξ

/-- Pointwise `L²`-type bound for the cutoff: in band `‖R - F‖² ≤ (E/δ)² ‖e‖²`, out of band
`‖R - F‖² = ‖F‖²`. -/
theorem norm_sq_cutoffRecon_sub_le {k z E δ : ℝ} (hz : 0 < z) (hδ : 0 < δ)
    (hδE : δ ≤ E) (F e : V → ℂ) (ξ : V) :
    ‖cutoffRecon k z (keff k z E δ) (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ ^ 2 ≤
      (E / δ) ^ 2 * ‖e ξ‖ ^ 2 +
        Set.indicator {ξ | keff k z E δ < transWave ξ} (fun ξ ↦ ‖F ξ‖ ^ 2) ξ := by
  by_cases hξ : transWave ξ ≤ keff k z E δ
  · rw [Set.indicator_of_notMem (by simpa using hξ), add_zero,
      norm_cutoffRecon_sub_of_le k z _ F e hξ, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) (by positivity)
    rw [le_div_iff₀ hδ, mul_comm]; exact (le_keff_iff hz hδ hδE ξ).mp hξ
  · have hξ' : ξ ∈ {ξ | keff k z E δ < transWave ξ} := lt_of_not_ge hξ
    rw [Set.indicator_of_mem hξ', cutoffRecon, ite_eq_right hξ, zero_sub, norm_neg]
    have : 0 ≤ (E / δ) ^ 2 * ‖e ξ‖ ^ 2 := by positivity
    linarith

/-- `L²` error of the cutoff reconstruction:
`∫ ‖R - F‖² ≤ (E/δ)² ∫ ‖e‖² + ∫_{2π‖ξ‖ > k_eff} ‖F‖²`. -/
theorem integral_norm_sq_cutoffRecon_sub_le [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {k z E δ : ℝ}
    (hz : 0 < z) (hδ : 0 < δ) (hδE : δ ≤ E) (F e : V → ℂ)
    (hF : Integrable (fun ξ ↦ ‖F ξ‖ ^ 2)) (he : Integrable (fun ξ ↦ ‖e ξ‖ ^ 2)) :
    ∫ ξ, ‖cutoffRecon k z (keff k z E δ) (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ ^ 2 ≤
      (E / δ) ^ 2 * (∫ ξ, ‖e ξ‖ ^ 2) +
        ∫ ξ in {ξ | keff k z E δ < transWave ξ}, ‖F ξ‖ ^ 2 := by
  have hS : MeasurableSet {ξ : V | keff k z E δ < transWave ξ} :=
    measurableSet_lt measurable_const (by unfold transWave; fun_prop)
  have h1 : ∫ ξ, ((E / δ) ^ 2 * ‖e ξ‖ ^ 2 +
        Set.indicator {ξ | keff k z E δ < transWave ξ} (fun ξ ↦ ‖F ξ‖ ^ 2) ξ) =
      (E / δ) ^ 2 * (∫ ξ, ‖e ξ‖ ^ 2) + ∫ ξ in {ξ | keff k z E δ < transWave ξ}, ‖F ξ‖ ^ 2 := by
    rw [integral_add (he.const_mul _) (hF.indicator hS), integral_const_mul,
      integral_indicator hS]
  rw [← h1]
  exact integral_mono_of_nonneg (ae_of_all _ fun ξ ↦ by positivity)
    ((he.const_mul _).add (hF.indicator hS))
    (ae_of_all _ fun ξ ↦ norm_sq_cutoffRecon_sub_le hz hδ hδE F e ξ)

/-! ### Tikhonov reconstruction -/

/-- Tikhonov reconstruction `R_α g = conj(P) g / (|P|² + α)`. -/
def tikhonovRecon (k z α : ℝ) (g : V → ℂ) (ξ : V) : ℂ :=
  starRingEnd ℂ (propagator k z ξ) * g ξ / ((‖propagator k z ξ‖ ^ 2 + α : ℝ) : ℂ)

/-- Exact Tikhonov error: bias `-α F/(|P|²+α)` plus filtered noise `conj(P) e/(|P|²+α)`. -/
theorem tikhonovRecon_sub {α : ℝ} (hα : 0 < α) (k z : ℝ) (F e : V → ℂ) (ξ : V) :
    tikhonovRecon k z α (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ =
      -((α : ℂ) * F ξ) / ((‖propagator k z ξ‖ ^ 2 + α : ℝ) : ℂ) +
        starRingEnd ℂ (propagator k z ξ) * e ξ / ((‖propagator k z ξ‖ ^ 2 + α : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < ‖propagator k z ξ‖ ^ 2 + α := by positivity
  have hne : ((‖propagator k z ξ‖ ^ 2 + α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc : starRingEnd ℂ (propagator k z ξ) * propagator k z ξ =
      ((‖propagator k z ξ‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.conj_mul']; push_cast; ring
  rw [tikhonovRecon]
  field_simp
  push_cast at hc ⊢
  linear_combination F ξ * hc

theorem div_sq_add_le {p α : ℝ} (hα : 0 < α) : p / (p ^ 2 + α) ≤ 1 / (2 * √α) := by
  have hs : 0 < √α := Real.sqrt_pos.mpr hα
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith [sq_nonneg (p - √α), Real.sq_sqrt hα.le]

/-- Tikhonov error bound: `‖R_α F - F‖ ≤ α/(|P|²+α) ‖F‖ + δ/(2√α)` under `‖e‖ ≤ δ`. -/
theorem norm_tikhonovRecon_sub_le {α δ : ℝ} (hα : 0 < α) (k z : ℝ) (F e : V → ℂ)
    (he : ∀ ξ, ‖e ξ‖ ≤ δ) (ξ : V) :
    ‖tikhonovRecon k z α (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ ≤
      α / (‖propagator k z ξ‖ ^ 2 + α) * ‖F ξ‖ + δ / (2 * √α) := by
  have hpos : (0 : ℝ) < ‖propagator k z ξ‖ ^ 2 + α := by positivity
  rw [tikhonovRecon_sub hα]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_div, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hpos]; ring
  · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      Complex.norm_conj]
    calc ‖propagator k z ξ‖ * ‖e ξ‖ / (‖propagator k z ξ‖ ^ 2 + α)
        = ‖propagator k z ξ‖ / (‖propagator k z ξ‖ ^ 2 + α) * ‖e ξ‖ := by ring
      _ ≤ 1 / (2 * √α) * δ :=
        mul_le_mul (div_sq_add_le hα) (he ξ) (norm_nonneg _) (by positivity)
      _ = δ / (2 * √α) := by ring

/-! ### Two-point (Le Cam) minimax lower bound and its matching upper bound -/

/-- **Two-point lower bound.** For ANY reconstruction map `R` from data to spectra and any
frequency `ξ₀`, some object with `‖F‖ ≤ E` and some noise with `‖e‖ ≤ δ` force
`‖R(P_z F + e)(ξ₀) - F(ξ₀)‖ ≥ min(E, δ e^{z√(q²-k²)})/2`. -/
theorem two_point_lower_bound (k z : ℝ) {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (R : (V → ℂ) → V → ℂ) (ξ₀ : V) :
    ∃ F e : V → ℂ, (∀ ξ, ‖F ξ‖ ≤ E) ∧ (∀ ξ, ‖e ξ‖ ≤ δ) ∧
      min E (δ * Real.exp (z * evanRate k ξ₀)) / 2 ≤
        ‖R (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ₀ - F ξ₀‖ := by
  classical
  set c : ℝ := min E (δ * Real.exp (z * evanRate k ξ₀))
  have hc0 : 0 ≤ c := le_min hE (by positivity)
  set F₂ : V → ℂ := fun ξ ↦ if ξ = ξ₀ then (c : ℂ) else 0
  have hF₂ : ∀ ξ, ‖F₂ ξ‖ ≤ E := fun ξ ↦ by
    by_cases h : ξ = ξ₀
    · simp only [F₂, ite_eq_left h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
      exact min_le_left _ _
    · simp [F₂, ite_eq_right h, hE]
  have he₁ : ∀ ξ, ‖propagator k z ξ * F₂ ξ‖ ≤ δ := fun ξ ↦ by
    by_cases h : ξ = ξ₀
    · subst h
      simp only [F₂, ite_eq_left rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc0, norm_propagator]
      calc Real.exp (-(z * evanRate k ξ)) * c
          ≤ Real.exp (-(z * evanRate k ξ)) * (δ * Real.exp (z * evanRate k ξ)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le
        _ = δ := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · simp [F₂, ite_eq_right h, hδ]
  have hdata : (fun ξ ↦ propagator k z ξ * (0 : V → ℂ) ξ + propagator k z ξ * F₂ ξ) =
      (fun ξ ↦ propagator k z ξ * F₂ ξ + (0 : V → ℂ) ξ) := by
    ext ξ; simp
  set r := R (fun ξ ↦ propagator k z ξ * F₂ ξ + (0 : V → ℂ) ξ) ξ₀
  have hsum : c ≤ ‖r - 0‖ + ‖r - F₂ ξ₀‖ := by
    have : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc c = ‖(r - 0) - (r - F₂ ξ₀)‖ := by simp [F₂, abs_of_nonneg hc0]
      _ ≤ _ := norm_sub_le _ _
  by_cases h1 : c / 2 ≤ ‖r - 0‖
  · refine ⟨0, fun ξ ↦ propagator k z ξ * F₂ ξ, fun ξ ↦ by simp [hE], he₁, ?_⟩
    rw [hdata]; exact h1
  · refine ⟨F₂, 0, hF₂, fun ξ ↦ by simp [hδ], ?_⟩
    linarith

/-- The matching upper bound: invert where the noise floor allows, report `0` elsewhere. -/
def thresholdRecon (k z E δ : ℝ) (g : V → ℂ) (ξ : V) : ℂ :=
  if δ * Real.exp (z * evanRate k ξ) ≤ E then g ξ / propagator k z ξ else 0

theorem thresholdRecon_error_le (k z : ℝ) {E δ : ℝ} (F e : V → ℂ) (hF : ∀ ξ, ‖F ξ‖ ≤ E)
    (he : ∀ ξ, ‖e ξ‖ ≤ δ) (ξ : V) :
    ‖thresholdRecon k z E δ (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ ≤
      min E (δ * Real.exp (z * evanRate k ξ)) := by
  unfold thresholdRecon
  split_ifs with h
  · rw [min_eq_right h, add_div, mul_div_cancel_left₀ _ (propagator_ne_zero k z ξ),
      add_sub_cancel_left,
      norm_div, norm_propagator, Real.exp_neg, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (he ξ) (Real.exp_pos _).le
  · rw [min_eq_left (le_of_not_ge h), zero_sub, norm_neg]; exact hF ξ

/-- **Minimax characterization** (pointwise noise and amplitude classes): the worst-case error at
`ξ₀` of the best method lies in `[m/2, m]` with `m = min(E, δ e^{z√(q²-k²)})`. -/
theorem minimax_pointwise (k z : ℝ) {E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ) (ξ₀ : V) :
    (∀ R : (V → ℂ) → V → ℂ, ∃ F e : V → ℂ, (∀ ξ, ‖F ξ‖ ≤ E) ∧ (∀ ξ, ‖e ξ‖ ≤ δ) ∧
      min E (δ * Real.exp (z * evanRate k ξ₀)) / 2 ≤
        ‖R (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ₀ - F ξ₀‖) ∧
    (∀ F e : V → ℂ, (∀ ξ, ‖F ξ‖ ≤ E) → (∀ ξ, ‖e ξ‖ ≤ δ) →
      ‖thresholdRecon k z E δ (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ₀ - F ξ₀‖ ≤
        min E (δ * Real.exp (z * evanRate k ξ₀))) :=
  ⟨fun R ↦ two_point_lower_bound k z hE hδ R ξ₀,
    fun F e hF he ↦ thresholdRecon_error_le k z F e hF he ξ₀⟩

/-- **Logarithmic barrier.** Beyond `k_eff` no method beats accuracy `E/2`: every reconstruction
map has worst-case error `≥ E/2` at each `ξ₀` with `2π‖ξ₀‖ > k_eff`, while
`k_eff ≤ k + log(E/δ)/z` grows only logarithmically in `E/δ`. -/
theorem no_resolution_beyond_keff {k z E δ : ℝ} (hz : 0 < z) (hδ : 0 < δ)
    (hδE : δ ≤ E) (R : (V → ℂ) → V → ℂ) {ξ₀ : V} (hξ₀ : keff k z E δ < transWave ξ₀) :
    ∃ F e : V → ℂ, (∀ ξ, ‖F ξ‖ ≤ E) ∧ (∀ ξ, ‖e ξ‖ ≤ δ) ∧
      E / 2 ≤ ‖R (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ₀ - F ξ₀‖ := by
  obtain ⟨F, e, hF, he, h⟩ := two_point_lower_bound k z (hδ.le.trans hδE) hδ.le R ξ₀
  refine ⟨F, e, hF, he, ?_⟩
  have : ¬ δ * Real.exp (z * evanRate k ξ₀) ≤ E := fun h' ↦
    (not_le.mpr hξ₀) ((le_keff_iff hz hδ hδE ξ₀).mpr h')
  rwa [min_eq_left (le_of_not_ge this)] at h

/-! ### Angular-spectrum modes solve the Helmholtz equation -/

/-- The angular-spectrum mode `u_ξ(x, z) = e^{2πi⟪ξ,x⟫} P_z(ξ)`: a plane wave for `2π‖ξ‖ ≤ k`,
an evanescent wave for `2π‖ξ‖ > k`. -/
def mode (k : ℝ) (ξ x : V) (z : ℝ) : ℂ :=
  Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * propagator k z ξ

theorem norm_mode (k : ℝ) (ξ x : V) (z : ℝ) :
    ‖mode k ξ x z‖ = Real.exp (-(z * evanRate k ξ)) := by
  rw [mode, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_propagator]

/-- Evanescent modes decay as `z → ∞`. -/
theorem tendsto_mode_of_evanescent {k : ℝ} (hk : 0 ≤ k) {ξ : V} (hξ : k < transWave ξ) (x : V) :
    Tendsto (fun z ↦ mode k ξ x z) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mode]
  have hs := (evanRate_pos_iff hk ξ).mpr hξ
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  exact tendsto_id.atTop_mul_const hs

theorem hasDerivAt_exp_line (A c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ A * Complex.exp (t * c)) (c * (A * Complex.exp (t * c))) t := by
  have h : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * c) c t := by
    simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).mul_const c
  convert (h.cexp).const_mul A using 1; ring

theorem deriv_deriv_exp_line (A c : ℂ) (t : ℝ) :
    deriv (deriv fun t : ℝ ↦ A * Complex.exp (t * c)) t = c ^ 2 * (A * Complex.exp (t * c)) := by
  have hd : deriv (fun t : ℝ ↦ A * Complex.exp (t * c)) =
      fun t : ℝ ↦ c * A * Complex.exp (t * c) := by
    ext s; rw [(hasDerivAt_exp_line A c s).deriv]; ring
  rw [hd, (hasDerivAt_exp_line (c * A) c t).deriv]; ring

theorem mode_line (k : ℝ) (ξ x v : V) (z t : ℝ) :
    mode k ξ (x + t • v) z =
      mode k ξ x z * Complex.exp (t * ((2 * π * ⟪ξ, v⟫ : ℝ) * I)) := by
  rw [mode, mode, mul_right_comm _ (propagator k z ξ), ← Complex.exp_add]
  congr 1; congr 1; rw [inner_add_right, inner_smul_right]; push_cast; ring

/-- Second transverse derivative of a mode along `v`: `-(2π⟪ξ,v⟫)² u`. -/
theorem deriv_deriv_mode_line (k : ℝ) (ξ x v : V) (z : ℝ) :
    deriv (deriv fun t : ℝ ↦ mode k ξ (x + t • v) z) 0 =
      -(((2 * π * ⟪ξ, v⟫) ^ 2 : ℝ) : ℂ) * mode k ξ x z := by
  have : (fun t : ℝ ↦ mode k ξ (x + t • v) z) =
      fun t : ℝ ↦ mode k ξ x z * Complex.exp (t * ((2 * π * ⟪ξ, v⟫ : ℝ) * I)) := by
    ext t; exact mode_line k ξ x v z t
  rw [this, deriv_deriv_exp_line]
  have hI : I ^ 2 = -1 := I_sq
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  linear_combination (2 * π * (⟪ξ, v⟫ : ℂ)) ^ 2 * mode k ξ x z * hI

/-- Axial second derivative of a mode: `(q² - k²) u`. -/
theorem deriv_deriv_mode_axial (k : ℝ) (ξ x : V) (z : ℝ) :
    deriv (deriv fun w : ℝ ↦ mode k ξ x w) z =
      (((transWave ξ ^ 2 - k ^ 2 : ℝ)) : ℂ) * mode k ξ x z := by
  have hd : deriv (fun w : ℝ ↦ mode k ξ x w) = fun w ↦
      Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * deriv (fun w ↦ propagator k w ξ) w := by
    ext w; exact ((hasDerivAt_propagator k w ξ).deriv ▸
      ((hasDerivAt_propagator k w ξ).const_mul _).deriv)
  rw [hd, ((hasDerivAt_deriv_propagator k z ξ).const_mul _).deriv, mode]; ring

/-- **Helmholtz equation for every angular-spectrum mode**, propagating or evanescent:
`Δ_⊥ u + ∂_z² u + k² u = 0` on all of `V × ℝ`, with `Δ_⊥` the sum of second derivatives along
any orthonormal basis of the transverse space. -/
theorem mode_helmholtz {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (k : ℝ) (ξ x : V)
    (z : ℝ) :
    (∑ i, deriv (deriv fun t : ℝ ↦ mode k ξ (x + t • b i) z) 0) +
      deriv (deriv fun w : ℝ ↦ mode k ξ x w) z + (k ^ 2 : ℂ) * mode k ξ x z = 0 := by
  simp only [deriv_deriv_mode_line, deriv_deriv_mode_axial]
  rw [← Finset.sum_mul]
  have hsum : ∑ i, (2 * π * ⟪ξ, b i⟫) ^ 2 = transWave ξ ^ 2 := by
    have := b.sum_inner_mul_inner ξ ξ
    simp only [real_inner_self_eq_norm_sq] at this
    rw [transWave, mul_pow, ← this, Finset.mul_sum]
    congr 1; ext i; rw [real_inner_comm (b i) ξ]; ring
  have : ∑ i, (((2 * π * ⟪ξ, b i⟫) ^ 2 : ℝ) : ℂ) = ((transWave ξ ^ 2 : ℝ) : ℂ) := by
    rw [← hsum]; push_cast; rfl
  rw [Finset.sum_neg_distrib, this]
  push_cast; ring

theorem deriv_deriv_sum_exp_line {J : Type*} (S : Finset J) (A c : J → ℂ) (t : ℝ) :
    deriv (deriv fun t : ℝ ↦ ∑ j ∈ S, A j * Complex.exp (t * c j)) t =
      ∑ j ∈ S, c j ^ 2 * (A j * Complex.exp (t * c j)) := by
  have hd : deriv (fun t : ℝ ↦ ∑ j ∈ S, A j * Complex.exp (t * c j)) =
      fun t : ℝ ↦ ∑ j ∈ S, (c j * A j) * Complex.exp (t * c j) := by
    ext s
    rw [(HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_exp_line (A j) (c j) s).deriv]
    congr 1; ext j; ring
  rw [hd, (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_exp_line (c j * A j) (c j) t).deriv]
  congr 1; ext j; ring

/-- A finite angular-spectrum superposition `u(x, z) = Σ_ξ a_ξ e^{2πi⟪ξ,x⟫} P_z(ξ)`. -/
def wave (k : ℝ) (S : Finset V) (a : V → ℂ) (x : V) (z : ℝ) : ℂ :=
  ∑ ξ ∈ S, a ξ * mode k ξ x z

theorem propagator_eq_exp_line (k z : ℝ) (ξ : V) :
    propagator k z ξ = Complex.exp (z * (I * axialWave k ξ)) := by
  rw [propagator]; congr 1; ring

/-- **Helmholtz equation for finite angular-spectrum superpositions** (propagating and evanescent
modes mixed): `Δ_⊥ u + ∂_z² u + k² u = 0` at every point of `V × ℝ`. -/
theorem wave_helmholtz {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (k : ℝ)
    (S : Finset V) (a : V → ℂ) (x : V) (z : ℝ) :
    (∑ i, deriv (deriv fun t : ℝ ↦ wave k S a (x + t • b i) z) 0) +
      deriv (deriv fun w : ℝ ↦ wave k S a x w) z + (k ^ 2 : ℂ) * wave k S a x z = 0 := by
  have hline : ∀ i, deriv (deriv fun t : ℝ ↦ wave k S a (x + t • b i) z) 0 =
      ∑ ξ ∈ S, -(((2 * π * ⟪ξ, b i⟫) ^ 2 : ℝ) : ℂ) * (a ξ * mode k ξ x z) := by
    intro i
    have : (fun t : ℝ ↦ wave k S a (x + t • b i) z) = fun t : ℝ ↦
        ∑ ξ ∈ S, (a ξ * mode k ξ x z) * Complex.exp (t * ((2 * π * ⟪ξ, b i⟫ : ℝ) * I)) := by
      ext t; unfold wave; congr 1; ext ξ; rw [mode_line]; ring
    rw [this, deriv_deriv_sum_exp_line]
    congr 1; ext ξ
    have hI : I ^ 2 = -1 := I_sq
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    push_cast
    linear_combination (2 * π * (⟪ξ, b i⟫ : ℂ)) ^ 2 * (a ξ * mode k ξ x z) * hI
  have haxial : deriv (deriv fun w : ℝ ↦ wave k S a x w) z =
      ∑ ξ ∈ S, (((transWave ξ ^ 2 - k ^ 2 : ℝ)) : ℂ) * (a ξ * mode k ξ x z) := by
    have : (fun w : ℝ ↦ wave k S a x w) = fun w : ℝ ↦
        ∑ ξ ∈ S, (a ξ * Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I)) *
          Complex.exp (w * (I * axialWave k ξ)) := by
      ext w; unfold wave mode; congr 1; ext ξ; rw [propagator_eq_exp_line]; ring
    rw [this, deriv_deriv_sum_exp_line]
    congr 1; ext ξ
    have hI : I ^ 2 = -1 := I_sq
    have h2 := axialWave_sq k ξ
    rw [mode, propagator_eq_exp_line]
    calc (I * axialWave k ξ) ^ 2 * (a ξ * Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          Complex.exp (z * (I * axialWave k ξ))) =
        I ^ 2 * axialWave k ξ ^ 2 * (a ξ * (Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          Complex.exp (z * (I * axialWave k ξ)))) := by ring
      _ = _ := by rw [hI, h2]; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hline i, haxial, Finset.sum_comm, wave, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ξ _ ↦ ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i, (2 * π * ⟪ξ, b i⟫) ^ 2 = transWave ξ ^ 2 := by
    have := b.sum_inner_mul_inner ξ ξ
    simp only [real_inner_self_eq_norm_sq] at this
    rw [transWave, mul_pow, ← this, Finset.mul_sum]
    congr 1; ext i; rw [real_inner_comm (b i) ξ]; ring
  have : ∑ i, -(((2 * π * ⟪ξ, b i⟫) ^ 2 : ℝ) : ℂ) = -((transWave ξ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_neg_distrib, ← hsum]; push_cast; rfl
  rw [this]; push_cast; ring

/-! ### Continuous angular-spectrum superpositions solve Helmholtz on `{z > 0}` -/

section Continuum

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem integrable_of_le_weight {a g : V → ℂ} {M : ℝ} (n : ℕ)
    (hw : Integrable fun ξ ↦ (1 + ‖ξ‖) ^ n * ‖a ξ‖) (hg : AEStronglyMeasurable g volume)
    (hle : ∀ ξ, ‖g ξ‖ ≤ M * ((1 + ‖ξ‖) ^ n * ‖a ξ‖)) : Integrable g :=
  Integrable.mono' (hw.const_mul M) hg (ae_of_all _ hle)

theorem one_le_one_add_norm (ξ : V) : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)

/-- Differentiation under the integral sign for `t ↦ ∫ a(ξ) B(ξ) e^{t c(ξ)} dξ`, with
`|c(ξ)| ≤ C(1+‖ξ‖)`, `|B e^{tc}| ≤ 1` on an open `t`-set and `(1+‖ξ‖)|a| ∈ L¹`. -/
theorem hasDerivAt_integral_exp_line {a B c : V → ℂ} {C : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (ha : AEStronglyMeasurable a volume) (hw : Integrable fun ξ ↦ (1 + ‖ξ‖) * ‖a ξ‖)
    (hB : Continuous B) (hc : Continuous c) (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖c ξ‖ ≤ C * (1 + ‖ξ‖))
    (hbd : ∀ t ∈ U, ∀ ξ, ‖B ξ * Complex.exp (t * c ξ)‖ ≤ 1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    HasDerivAt (fun t : ℝ ↦ ∫ ξ, a ξ * (B ξ * Complex.exp (t * c ξ)))
      (∫ ξ, c ξ * (a ξ * (B ξ * Complex.exp (t₀ * c ξ)))) t₀ := by
  have hw1 : Integrable fun ξ ↦ (1 + ‖ξ‖) ^ 1 * ‖a ξ‖ := by simpa using hw
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ξ ↦ a ξ * (B ξ * Complex.exp (t * c ξ))) volume :=
    fun t ↦ ha.mul
      (by fun_prop : Continuous fun ξ ↦ B ξ * Complex.exp (t * c ξ)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t ξ ↦
      c ξ * (a ξ * (B ξ * Complex.exp (t * c ξ)))) (bound := fun ξ ↦ C * ((1 + ‖ξ‖) * ‖a ξ‖))
      (hU.mem_nhds ht₀) (Eventually.of_forall hmeas) ?_ ?_ ?_ (hw.const_mul C) ?_).2
  · refine integrable_of_le_weight 1 hw1 (hmeas t₀) (M := 1) fun ξ ↦ ?_
    rw [norm_mul, one_mul, pow_one]
    calc ‖a ξ‖ * ‖B ξ * Complex.exp (t₀ * c ξ)‖ ≤ ‖a ξ‖ * 1 :=
          mul_le_mul_of_nonneg_left (hbd t₀ ht₀ ξ) (norm_nonneg _)
      _ ≤ (1 + ‖ξ‖) * ‖a ξ‖ := by
          rw [mul_one]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_one_add_norm ξ)
  · exact hc.aestronglyMeasurable.mul (hmeas t₀)
  · refine ae_of_all _ fun ξ t ht ↦ ?_
    rw [norm_mul, norm_mul]
    calc ‖c ξ‖ * (‖a ξ‖ * ‖B ξ * Complex.exp (t * c ξ)‖) ≤ (C * (1 + ‖ξ‖)) * (‖a ξ‖ * 1) :=
          mul_le_mul (hC ξ) (mul_le_mul_of_nonneg_left (hbd t ht ξ) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = C * ((1 + ‖ξ‖) * ‖a ξ‖) := by ring
  · refine ae_of_all _ fun ξ t _ ↦ ?_
    have := (hasDerivAt_exp_line (a ξ * B ξ) (c ξ) t)
    convert this using 1
    · ext s; ring
    · ring

theorem deriv_deriv_integral_exp_line {a B c : V → ℂ} {C : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (ha : AEStronglyMeasurable a volume) (hw : Integrable fun ξ ↦ (1 + ‖ξ‖) ^ 2 * ‖a ξ‖)
    (hB : Continuous B) (hc : Continuous c) (hC0 : 0 ≤ C) (hC : ∀ ξ, ‖c ξ‖ ≤ C * (1 + ‖ξ‖))
    (hbd : ∀ t ∈ U, ∀ ξ, ‖B ξ * Complex.exp (t * c ξ)‖ ≤ 1) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    deriv (deriv fun t : ℝ ↦ ∫ ξ, a ξ * (B ξ * Complex.exp (t * c ξ))) t₀ =
      ∫ ξ, c ξ ^ 2 * (a ξ * (B ξ * Complex.exp (t₀ * c ξ))) := by
  have hw1 : Integrable fun ξ ↦ (1 + ‖ξ‖) * ‖a ξ‖ := by
    have hm : Continuous fun ξ : V ↦ 1 + ‖ξ‖ := by fun_prop
    refine Integrable.mono' hw (hm.aestronglyMeasurable.mul ha.norm) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_one_add_norm ξ)
  have hca : AEStronglyMeasurable (fun ξ ↦ c ξ * a ξ) volume := hc.aestronglyMeasurable.mul ha
  have hwc : Integrable fun ξ ↦ (1 + ‖ξ‖) * ‖c ξ * a ξ‖ := by
    have hm : Continuous fun ξ : V ↦ 1 + ‖ξ‖ := by fun_prop
    refine Integrable.mono' (hw.const_mul C) (hm.aestronglyMeasurable.mul hca.norm)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
    calc (1 + ‖ξ‖) * (‖c ξ‖ * ‖a ξ‖) ≤ (1 + ‖ξ‖) * ((C * (1 + ‖ξ‖)) * ‖a ξ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))
            (by positivity)
      _ = C * ((1 + ‖ξ‖) ^ 2 * ‖a ξ‖) := by ring
  have hev : (deriv fun t : ℝ ↦ ∫ ξ, a ξ * (B ξ * Complex.exp (t * c ξ))) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ ξ, (c ξ * a ξ) * (B ξ * Complex.exp (t * c ξ)) := by
    filter_upwards [hU.mem_nhds ht₀] with t ht
    rw [(hasDerivAt_integral_exp_line hU ha hw1 hB hc hC0 hC hbd ht).deriv]
    congr 1; ext ξ; ring
  rw [hev.deriv_eq, (hasDerivAt_integral_exp_line hU hca hwc hB hc hC0 hC hbd ht₀).deriv]
  congr 1; ext ξ; ring

/-- The field `u(x, z) = ∫ a(ξ) e^{2πi⟪ξ,x⟫} P_z(ξ) dξ` of an angular spectrum `a`. -/
def field (k : ℝ) (a : V → ℂ) (x : V) (z : ℝ) : ℂ := ∫ ξ, a ξ * mode k ξ x z

theorem continuous_mode_freq (k : ℝ) (x : V) (z : ℝ) : Continuous fun ξ : V ↦ mode k ξ x z := by
  unfold mode propagator axialWave propRate evanRate transWave; fun_prop

theorem norm_axialWave_le (k : ℝ) (ξ : V) :
    ‖I * axialWave k ξ‖ ≤ (|k| + 2 * π) * (1 + ‖ξ‖) := by
  rw [norm_mul, Complex.norm_I, one_mul]
  have hsq : ‖axialWave k ξ‖ ^ 2 = |k ^ 2 - transWave ξ ^ 2| := by
    have h := congrArg (‖·‖) (axialWave_sq k ξ)
    simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hq : transWave ξ ≤ 2 * π * ‖ξ‖ := le_rfl
  have hb : |k ^ 2 - transWave ξ ^ 2| ≤ (|k| + transWave ξ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_abs k, abs_nonneg k, transWave_nonneg ξ]
  have h1 : ‖axialWave k ξ‖ ≤ |k| + transWave ξ := by
    have := pow_le_pow_left₀ (norm_nonneg _) (le_refl ‖axialWave k ξ‖) 2
    nlinarith [norm_nonneg (axialWave k ξ), abs_nonneg k, transWave_nonneg ξ, hsq ▸ hb]
  have hpi : 0 ≤ π := Real.pi_pos.le
  calc ‖axialWave k ξ‖ ≤ |k| + 2 * π * ‖ξ‖ := h1
    _ ≤ (|k| + 2 * π) * (1 + ‖ξ‖) := by nlinarith [abs_nonneg k, norm_nonneg ξ]

/-- **Helmholtz equation in the open half-space `{z > 0}`** for the field of every angular
spectrum `a` with `(1+‖ξ‖)² a ∈ L¹` (evanescent part included):
`Δ_⊥ u + ∂_z² u + k² u = 0`, derivatives taken under the integral. -/
theorem field_helmholtz {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (k : ℝ)
    {a : V → ℂ} (ha : AEStronglyMeasurable a volume)
    (hw : Integrable fun ξ ↦ (1 + ‖ξ‖) ^ 2 * ‖a ξ‖) (x : V) {z : ℝ} (hz : 0 < z) :
    (∑ i, deriv (deriv fun t : ℝ ↦ field k a (x + t • b i) z) 0) +
      deriv (deriv fun w : ℝ ↦ field k a x w) z + (k ^ 2 : ℂ) * field k a x z = 0 := by
  -- transverse second derivatives
  have hline : ∀ i, deriv (deriv fun t : ℝ ↦ field k a (x + t • b i) z) 0 =
      ∫ ξ, ((2 * π * ⟪ξ, b i⟫ : ℝ) * I) ^ 2 * (a ξ * mode k ξ x z) := by
    intro i
    have hf : (fun t : ℝ ↦ field k a (x + t • b i) z) = fun t : ℝ ↦
        ∫ ξ, a ξ * (mode k ξ x z * Complex.exp (t * ((2 * π * ⟪ξ, b i⟫ : ℝ) * I))) := by
      ext t; unfold field; congr 1; ext ξ; rw [mode_line]
    have hcont : Continuous fun ξ : V ↦ ((2 * π * ⟪ξ, b i⟫ : ℝ) : ℂ) * I := by fun_prop
    have hCb : ∀ ξ : V, ‖((2 * π * ⟪ξ, b i⟫ : ℝ) : ℂ) * I‖ ≤ 2 * π * (1 + ‖ξ‖) := by
      intro ξ
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have h1 : |⟪ξ, b i⟫| ≤ ‖ξ‖ := by
        calc |⟪ξ, b i⟫| ≤ ‖ξ‖ * ‖b i‖ := abs_real_inner_le_norm _ _
          _ = ‖ξ‖ := by rw [b.orthonormal.1 i, mul_one]
      nlinarith [Real.pi_pos]
    have hbd : ∀ t ∈ (Set.univ : Set ℝ), ∀ ξ : V,
        ‖mode k ξ x z * Complex.exp (t * ((2 * π * ⟪ξ, b i⟫ : ℝ) * I))‖ ≤ 1 := by
      intro t _ ξ
      rw [← mode_line, norm_mode, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hz.le (evanRate_nonneg k ξ)
    have hpos : (0 : ℝ) ≤ 2 * π := by positivity
    rw [hf, deriv_deriv_integral_exp_line isOpen_univ ha hw (continuous_mode_freq k x z) hcont
      hpos hCb hbd (Set.mem_univ _)]
    congr 1; ext ξ; simp
  -- axial second derivative
  have haxial : deriv (deriv fun w : ℝ ↦ field k a x w) z =
      ∫ ξ, (I * axialWave k ξ) ^ 2 * (a ξ * mode k ξ x z) := by
    have hf : (fun w : ℝ ↦ field k a x w) = fun w : ℝ ↦
        ∫ ξ, a ξ * (Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          Complex.exp (w * (I * axialWave k ξ))) := by
      ext w; unfold field mode; congr 1; ext ξ; rw [propagator_eq_exp_line]
    have hB : Continuous fun ξ : V ↦ Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) := by fun_prop
    have hc : Continuous fun ξ : V ↦ I * axialWave k ξ := by
      unfold axialWave propRate evanRate transWave; fun_prop
    have hbd : ∀ w ∈ Set.Ioi (0 : ℝ), ∀ ξ : V, ‖Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        Complex.exp (w * (I * axialWave k ξ))‖ ≤ 1 := by
      intro w hw' ξ
      rw [← propagator_eq_exp_line, ← mode, norm_mode, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (le_of_lt hw') (evanRate_nonneg k ξ)
    have hpos : (0 : ℝ) ≤ |k| + 2 * π := by positivity
    rw [hf, deriv_deriv_integral_exp_line isOpen_Ioi ha hw hB hc hpos (norm_axialWave_le k) hbd hz]
    congr 1; ext ξ; rw [mode, propagator_eq_exp_line]
  -- integrability of the pieces
  have hmode : ∀ (c : V → ℂ) (M : ℝ), Continuous c → (∀ ξ, ‖c ξ‖ ≤ M * (1 + ‖ξ‖) ^ 2) →
      Integrable fun ξ ↦ c ξ * (a ξ * mode k ξ x z) := by
    intro c M hc hM
    refine integrable_of_le_weight 2 hw
      (hc.aestronglyMeasurable.mul (ha.mul (continuous_mode_freq k x z).aestronglyMeasurable))
      (M := M) fun ξ ↦ ?_
    rw [norm_mul, norm_mul, norm_mode]
    have he : Real.exp (-(z * evanRate k ξ)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hz.le (evanRate_nonneg k ξ)
    calc ‖c ξ‖ * (‖a ξ‖ * Real.exp (-(z * evanRate k ξ))) ≤ (M * (1 + ‖ξ‖) ^ 2) * (‖a ξ‖ * 1) :=
          mul_le_mul (hM ξ) (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (by positivity)
            ((norm_nonneg _).trans (hM ξ))
      _ = M * ((1 + ‖ξ‖) ^ 2 * ‖a ξ‖) := by ring
  have hsq_le : ∀ (M : ℝ) (c : V → ℂ), (∀ ξ, ‖c ξ‖ ≤ M * (1 + ‖ξ‖)) →
      ∀ ξ, ‖c ξ ^ 2‖ ≤ M ^ 2 * (1 + ‖ξ‖) ^ 2 := by
    intro M c hM ξ
    rw [norm_pow]
    calc ‖c ξ‖ ^ 2 ≤ (M * (1 + ‖ξ‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM ξ) 2
      _ = _ := by ring
  have hint_line : ∀ i, Integrable fun ξ ↦
      ((2 * π * ⟪ξ, b i⟫ : ℝ) * I) ^ 2 * (a ξ * mode k ξ x z) := by
    intro i
    refine hmode _ ((2 * π) ^ 2) (by fun_prop) (hsq_le (2 * π) _ fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h1 : |⟪ξ, b i⟫| ≤ ‖ξ‖ := by
      calc |⟪ξ, b i⟫| ≤ ‖ξ‖ * ‖b i‖ := abs_real_inner_le_norm _ _
        _ = ‖ξ‖ := by rw [b.orthonormal.1 i, mul_one]
    nlinarith [Real.pi_pos]
  have hint_ax : Integrable fun ξ ↦ (I * axialWave k ξ) ^ 2 * (a ξ * mode k ξ x z) :=
    hmode _ _ (by unfold axialWave propRate evanRate transWave; fun_prop)
      (hsq_le _ _ (norm_axialWave_le k))
  have hint_0 : Integrable fun ξ ↦ (k ^ 2 : ℂ) * (a ξ * mode k ξ x z) :=
    hmode _ (|k| ^ 2) continuous_const fun ξ ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_one_add_norm ξ))
  simp only [hline, haxial]
  rw [← integral_finsetSum _ fun i _ ↦ hint_line i, field, ← integral_const_mul,
    ← integral_add (integrable_finsetSum _ fun i _ ↦ hint_line i) hint_ax]
  have hA : Integrable fun ξ ↦ (∑ i, (((2 * π * ⟪ξ, b i⟫ : ℝ) : ℂ) * I) ^ 2 *
      (a ξ * mode k ξ x z)) + (I * axialWave k ξ) ^ 2 * (a ξ * mode k ξ x z) :=
    (integrable_finsetSum _ fun i _ ↦ hint_line i).add hint_ax
  rw [← integral_add hA hint_0]
  refine integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.zero_apply]
  rw [← Finset.sum_mul]
  have hsum : ∑ i, (2 * π * ⟪ξ, b i⟫) ^ 2 = transWave ξ ^ 2 := by
    have := b.sum_inner_mul_inner ξ ξ
    simp only [real_inner_self_eq_norm_sq] at this
    rw [transWave, mul_pow, ← this, Finset.mul_sum]
    congr 1; ext i; rw [real_inner_comm (b i) ξ]; ring
  have hI : I ^ 2 = -1 := I_sq
  have hs : ∑ i, (((2 * π * ⟪ξ, b i⟫ : ℝ) : ℂ) * I) ^ 2 = -((transWave ξ ^ 2 : ℝ) : ℂ) := by
    rw [← hsum]; push_cast
    rw [← Finset.sum_neg_distrib]; congr 1; ext i
    linear_combination (2 * π * (⟪ξ, b i⟫ : ℂ)) ^ 2 * hI
  rw [hs, mul_pow, hI, axialWave_sq]; push_cast; ring

end Continuum

/-! ### The 3D problem: transverse plane `ℝ²`, beam axis `z` -/

/-- The transverse plane of the 3D problem. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- In the 3D problem the super-resolved evanescent band `k < 2π‖ξ‖ ≤ k_eff` is nonempty: it
contains `ξ = (k_eff/2π) e₀`. -/
theorem exists_superresolved_frequency {k z E δ : ℝ} (hk : 0 ≤ k) (hz : 0 < z) (hδ : 0 < δ)
    (hδE : δ < E) : ∃ ξ : Plane, k < transWave ξ ∧ transWave ξ ≤ keff k z E δ := by
  refine ⟨EuclideanSpace.single 0 (keff k z E δ / (2 * π)), ?_⟩
  have hK : 0 ≤ keff k z E δ := Real.sqrt_nonneg _
  have ht : transWave (EuclideanSpace.single (0 : Fin 2) (keff k z E δ / (2 * π))) =
      keff k z E δ := by
    rw [transWave, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hK (by positivity))]
    field_simp
  rw [ht]; exact ⟨lt_keff hk hz hδ hδE, le_rfl⟩

/-- **Capstone (3D).** For the transverse plane `ℝ²`, wavenumber `k ≥ 0`, stand-off `z > 0`,
noise `δ` and accuracy `E` with `0 < δ < E`:
* every angular-spectrum mode solves `Δ_⊥ u + ∂_z² u + k² u = 0`, and `P_{z₁+z₂} = P_{z₁} P_{z₂}`;
* the `L²` propagator loses exactly the evanescent energy as `z → ∞` (Abbe);
* `k < k_eff ≤ k + log(E/δ)/z`, cutoff inversion reaches accuracy `E` on `2π‖ξ‖ ≤ k_eff`, a
  nonempty part of which lies beyond the Abbe disc;
* beyond `k_eff` every reconstruction map has worst-case error `≥ E/2`. -/
theorem angularSpectrumEvanescentSuperResolution3D {k z E δ : ℝ} (hk : 0 ≤ k) (hz : 0 < z)
    (hδ : 0 < δ) (hδE : δ < E) :
    (∀ (ξ x : Plane) (w : ℝ), (∑ i, deriv (deriv fun t : ℝ ↦
        mode k ξ (x + t • EuclideanSpace.basisFun (Fin 2) ℝ i) w) 0) +
      deriv (deriv fun w : ℝ ↦ mode k ξ x w) w + (k ^ 2 : ℂ) * mode k ξ x w = 0) ∧
    (∀ (a : Plane → ℂ), AEStronglyMeasurable a volume →
      Integrable (fun ξ ↦ (1 + ‖ξ‖) ^ 2 * ‖a ξ‖) → ∀ (x : Plane) (w : ℝ), 0 < w →
      (∑ i, deriv (deriv fun t : ℝ ↦
        field k a (x + t • EuclideanSpace.basisFun (Fin 2) ℝ i) w) 0) +
      deriv (deriv fun w : ℝ ↦ field k a x w) w + (k ^ 2 : ℂ) * field k a x w = 0) ∧
    (∀ (z₁ z₂ : ℝ) (ξ : Plane), propagator k (z₁ + z₂) ξ = propagator k z₁ ξ * propagator k z₂ ξ) ∧
    (∀ f : Lp (α := Plane) ℂ 2 volume,
      Tendsto (fun z : ℝ ↦ ‖propL2 Plane k (le_max_right z 0) f‖ ^ 2) atTop
        (𝓝 (∫ ξ in passBand k, ‖((𝓕 f : Lp (α := Plane) ℂ 2 volume) : Plane → ℂ) ξ‖ ^ 2))) ∧
    (k < keff k z E δ ∧ keff k z E δ ≤ k + Real.log (E / δ) / z) ∧
    (∃ ξ : Plane, k < transWave ξ ∧ transWave ξ ≤ keff k z E δ) ∧
    (∀ (F e : Plane → ℂ), (∀ ξ, ‖e ξ‖ ≤ δ) → ∀ ξ, transWave ξ ≤ keff k z E δ →
      ‖cutoffRecon k z (keff k z E δ) (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ - F ξ‖ ≤ E) ∧
    (∀ (R : (Plane → ℂ) → Plane → ℂ) (ξ₀ : Plane), keff k z E δ < transWave ξ₀ →
      ∃ F e : Plane → ℂ, (∀ ξ, ‖F ξ‖ ≤ E) ∧ (∀ ξ, ‖e ξ‖ ≤ δ) ∧
        E / 2 ≤ ‖R (fun ξ ↦ propagator k z ξ * F ξ + e ξ) ξ₀ - F ξ₀‖) :=
  ⟨fun ξ x w ↦ mode_helmholtz _ k ξ x w,
    fun _ ha hw x _ hw' ↦ field_helmholtz _ k ha hw x hw', fun z₁ z₂ ξ ↦ propagator_add k z₁ z₂ ξ,
    fun f ↦ abbe_energy_limit hk f, ⟨lt_keff hk hz hδ hδE, keff_le hk hz hδ hδE.le⟩,
    exists_superresolved_frequency hk hz hδ hδE,
    fun F e he _ hξ ↦ cutoffRecon_error_le hz hδ hδE.le F e he hξ,
    fun R _ hξ₀ ↦ no_resolution_beyond_keff hz hδ hδE.le R hξ₀⟩

end MathlibExt.Analysis.Scattering.AngularSpectrumEvanescentSuperResolution3D
