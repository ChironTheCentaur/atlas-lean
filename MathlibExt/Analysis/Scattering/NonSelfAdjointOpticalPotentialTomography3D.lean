/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
public import MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D

/-!
# Non-Self-Adjoint Optical Potential Tomography in 3D

Track L, rung L3. An **optical potential** `V = V_R - i V_I` with absorption `V_I ≥ 0` enters the
3D Schrödinger/Helmholtz equation `(Δ + k² - V) u = 0`, i.e. the Lippmann–Schwinger equation of
`HelmholtzVolumeScattering` with complex contrast `η = -V / k²` (`contrastOf`), so
`Im η = V_I / k² ≥ 0`. The Hamiltonian `H = H₀ + V_R - i V_I` is not self-adjoint.

## Main results

1. **Upper-half-plane resolvent bounds** (abstract, bounded operators on a complex Hilbert
   space). `IsAbsorbing c T` means `Im ⟪u, T u⟫ ≤ -c ‖u‖²`. Then for every `z` with
   `c + Im z > 0` the operator `T - z` is invertible with `‖(T - z)⁻¹‖ ≤ (c + Im z)⁻¹`
   (`exists_resolvent_of_isAbsorbing`). `A - i W` with `A` symmetric (self-adjoint) and `W ≥ c`
   is absorbing at rate `c` (`isAbsorbing_sub_I_smul`). So `c = 0` gives the upper-half-plane bound
   `‖(H - z)⁻¹‖ ≤ 1 / Im z`, and strict absorption `W ≥ c > 0` extends the resolvent to the
   real axis with `‖(H - E)⁻¹‖ ≤ 1 / c` (`resolvent_real_axis_of_strict_absorption`).
2. **Strict absorption deficit in the optical theorem** (on the 3D optical theorem of rung C2):
   extinction minus radiated power equals the absorbed power,
   `Im u_∞(d, d) - (k⁴ / 4π) Rad = (1 / 4π) ∫_X V_I |u|²` (`extinction_sub_radiation_eq`), and
   it is **strictly positive** as soon as `V_I > 0` on a set of positive measure where `u ≠ 0`
   (`strict_absorption_deficit`); it vanishes iff `V_I |u|² = 0` a.e.
   (`absorption_deficit_eq_zero_iff`). In the subcritical regime `‖V_{k,X}(η)‖ < 1/2` the total
   field never vanishes (`ae_norm_ge_of_norm_lt_half`), so `V_I > 0` on a set of positive measure
   is enough (`strict_absorption_deficit_of_small`), and a ball witness realizes it
   (`exists_strictly_absorbing_ball_witness`).
3. **Separate recovery of `V_R` and `V_I` (Born level)**. The Born far field at wavenumber `k`
   is `u_∞^B(θ̂; d) = -(1/4π) 𝒯V(k(θ̂ - d))` with `𝒯g(ξ) = ∫_X e^{-i⟨y,ξ⟩} g(y) dy`
   (`bornFarField_eq_transform`). Because `V_R`, `V_I` are real, pairing the datum with its
   **transmitter/receiver-swapped** partner separates them in closed form:
   `𝒯V_R(ξ) = -2π (u_∞^B(θ̂; d) + conj u_∞^B(d; θ̂))`,
   `𝒯V_I(ξ) = -2πi (u_∞^B(θ̂; d) - conj u_∞^B(d; θ̂))`, `ξ = k(θ̂ - d)`
   (`transform_opticalRe_eq_born`, `transform_opticalIm_eq_born`), with the linear stability
   bound `|𝒯ΔV_{R,I}(ξ)| ≤ 2π (|Δu_∞^B(θ̂; d)| + |Δu_∞^B(d; θ̂)|)`
   (`norm_transform_opticalRe_sub_le`, `norm_transform_opticalIm_sub_le`). Multi-frequency
   Born data (all `k > 0`, unit `θ̂`, `d`) determine `V_R` and `V_I` separately a.e. on `X`
   (`born_separate_uniqueness`), and the Born forward amplitude measures the total absorption
   `Im u_∞^B(d; d) = (1/4π) ∫_X V_I ≥ 0` (`im_bornFarField_forward`).

## Scope

The resolvent theorem is for bounded operators (`E →L[ℂ] E`); the unbounded Schrödinger operator
`-Δ + V` is not built. The optical theorem is in C2's energy-identity form (radiation term as the
double integral of `Im G_k`; the `S²` Funk–Hecke form is not proved). Recovery of `V_R`, `V_I` is
Born-level (first-order data); nonlinear separate recovery is not attacked.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D

open MeasureTheory Metric Set Filter Topology FourierTransform
open scoped ENNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.OpticalTheoremReciprocity3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND (fourier_ae_eq_L2_Rd)
open ContinuousLinearMap

/-! ### Section 1: Upper-half-plane resolvent bounds for absorbing operators -/

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `T` **absorbs at rate `c`**: `Im ⟪u, T u⟫ ≤ -c ‖u‖²` for every `u` (`c = 0`: dissipative). -/
def IsAbsorbing (c : ℝ) (T : E →L[ℂ] E) : Prop :=
  ∀ u : E, (inner ℂ u (T u)).im ≤ -c * ‖u‖ ^ 2

theorem im_inner_sub_smul_one (T : E →L[ℂ] E) (z : ℂ) (u : E) :
    (inner ℂ u ((T - z • (1 : E →L[ℂ] E)) u)).im = (inner ℂ u (T u)).im - z.im * ‖u‖ ^ 2 := by
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, Complex.sub_im]
  congr 1
  simp [Complex.mul_im, pow_two]

/-- Quadratic lower bound `(c + Im z) ‖u‖² ≤ ‖u‖ ‖(T - z) u‖`. -/
theorem sq_le_norm_mul_norm_sub_smul {c : ℝ} {T : E →L[ℂ] E} (hT : IsAbsorbing c T) (z : ℂ)
    (u : E) : (c + z.im) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖(T - z • (1 : E →L[ℂ] E)) u‖ := by
  have h1 := im_inner_sub_smul_one T z u
  have h2 := hT u
  have h3 : -(inner ℂ u ((T - z • (1 : E →L[ℂ] E)) u)).im ≤
      ‖inner ℂ u ((T - z • (1 : E →L[ℂ] E)) u)‖ :=
    (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  have h4 := norm_inner_le_norm (𝕜 := ℂ) u ((T - z • (1 : E →L[ℂ] E)) u)
  nlinarith

/-- **Resolvent lower bound** `(c + Im z) ‖u‖ ≤ ‖(T - z) u‖` for an absorbing `T`. -/
theorem lower_bound_of_isAbsorbing {c : ℝ} {T : E →L[ℂ] E} (hT : IsAbsorbing c T) (z : ℂ)
    (u : E) : (c + z.im) * ‖u‖ ≤ ‖(T - z • (1 : E →L[ℂ] E)) u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h := sq_le_norm_mul_norm_sub_smul hT z u
  have : (c + z.im) * ‖u‖ * ‖u‖ ≤ ‖(T - z • (1 : E →L[ℂ] E)) u‖ * ‖u‖ := by nlinarith
  exact le_of_mul_le_mul_right this hpos

theorem ker_sub_smul_eq_bot {c : ℝ} {T : E →L[ℂ] E} (hT : IsAbsorbing c T) {z : ℂ}
    (hz : 0 < c + z.im) : (T - z • (1 : E →L[ℂ] E)).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  have hu' : (T - z • (1 : E →L[ℂ] E)) u = 0 := hu
  have h := lower_bound_of_isAbsorbing hT z u
  rw [hu', norm_zero] at h
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg u])

theorem range_sub_smul_eq_top [CompleteSpace E] {c : ℝ} {T : E →L[ℂ] E} (hT : IsAbsorbing c T)
    {z : ℂ} (hz : 0 < c + z.im) : (T - z • (1 : E →L[ℂ] E)).range = ⊤ := by
  set S := T - z • (1 : E →L[ℂ] E)
  have hanti : AntilipschitzWith (Real.toNNReal (c + z.im)⁻¹) S := by
    refine S.antilipschitz_of_bound fun u => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hz.le)]
    have h := lower_bound_of_isAbsorbing hT z u
    rw [inv_mul_eq_div, le_div_iff₀ hz]
    linarith
  have hclosed : IsClosed (S.range : Set E) := hanti.isClosed_range S.uniformContinuous
  have := hclosed.completeSpace_coe
  rw [← S.range.orthogonal_orthogonal, Submodule.eq_top_iff']
  intro v w hw
  obtain rfl : w = 0 := by
    have h0 : inner ℂ w (S w) = 0 := by
      have := hw (S w) ⟨w, rfl⟩
      rwa [← inner_conj_symm, map_eq_zero] at this
    have h1 := im_inner_sub_smul_one T z w
    rw [h0, Complex.zero_im] at h1
    have h2 := hT w
    have h3 : (c + z.im) * ‖w‖ ^ 2 ≤ 0 := by nlinarith
    have h4 : ‖w‖ ^ 2 ≤ 0 := by
      by_contra hc
      nlinarith [not_le.mp hc]
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg w])
  exact inner_zero_left _

/-- **Resolvent of an absorbing operator.** If `Im ⟪u, T u⟫ ≤ -c ‖u‖²` and `c + Im z > 0`, then
`T - z` has a two-sided bounded inverse `R(z)` with `‖R(z)‖ ≤ (c + Im z)⁻¹`. -/
theorem exists_resolvent_of_isAbsorbing [CompleteSpace E] {c : ℝ} {T : E →L[ℂ] E}
    (hT : IsAbsorbing c T) {z : ℂ} (hz : 0 < c + z.im) :
    ∃ Rz : E →L[ℂ] E,
      (T - z • (1 : E →L[ℂ] E)).comp Rz = 1 ∧ Rz.comp (T - z • (1 : E →L[ℂ] E)) = 1 ∧
      ‖Rz‖ ≤ (c + z.im)⁻¹ := by
  set S := T - z • (1 : E →L[ℂ] E)
  have hk := ker_sub_smul_eq_bot hT hz
  have hr := range_sub_smul_eq_top hT hz
  set e := ContinuousLinearEquiv.ofBijective S hk hr
  refine ⟨(e.symm : E →L[ℂ] E), ?_, ?_, ?_⟩
  · ext v
    exact ContinuousLinearEquiv.ofBijective_apply_symm_apply S hk hr v
  · ext v
    exact ContinuousLinearEquiv.ofBijective_symm_apply_apply S hk hr v
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hz.le) fun v => ?_
    have h := lower_bound_of_isAbsorbing hT z (e.symm v)
    have hS : S (e.symm v) = v := ContinuousLinearEquiv.ofBijective_apply_symm_apply S hk hr v
    rw [hS] at h
    change ‖e.symm v‖ ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ hz]
    linarith

/-- `H = A - i W` with `A` self-adjoint and `Re ⟪u, W u⟫ ≥ c ‖u‖²` absorbs at rate `c`. -/
theorem isAbsorbing_sub_I_smul {A W : E →L[ℂ] E} (hA : (A : E →ₗ[ℂ] E).IsSymmetric) {c : ℝ}
    (hW : ∀ u, c * ‖u‖ ^ 2 ≤ (inner ℂ u (W u)).re) :
    IsAbsorbing c (A - Complex.I • W) := by
  intro u
  have hAr : (inner ℂ u (A u)).im = 0 :=
    LinearMap.IsSymmetric.im_inner_self_apply hA u
  rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_im, hAr,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  linarith [hW u]

/-- **Upper-half-plane resolvent bound** for `H = A - i W`, `A` self-adjoint, `W ≥ 0`:
for `Im z > 0`, `H - z` is invertible and `‖(H - z)⁻¹‖ ≤ 1 / Im z`. -/
theorem resolvent_upper_half_plane [CompleteSpace E] {A W : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hW : ∀ u, 0 ≤ (inner ℂ u (W u)).re) {z : ℂ} (hz : 0 < z.im) :
    ∃ Rz : E →L[ℂ] E,
      (A - Complex.I • W - z • (1 : E →L[ℂ] E)).comp Rz = 1 ∧
      Rz.comp (A - Complex.I • W - z • (1 : E →L[ℂ] E)) = 1 ∧ ‖Rz‖ ≤ (z.im)⁻¹ := by
  have hT : IsAbsorbing 0 (A - Complex.I • W) :=
    isAbsorbing_sub_I_smul hA fun u => by simpa using hW u
  simpa using exists_resolvent_of_isAbsorbing hT (by simpa using hz)

/-- **Strict absorption reaches the real axis:** if `Re ⟪u, W u⟫ ≥ c ‖u‖²` with `c > 0`, then
for every real energy `E₀` the operator `A - i W - E₀` is invertible with
`‖(A - i W - E₀)⁻¹‖ ≤ 1 / c`. -/
theorem resolvent_real_axis_of_strict_absorption [CompleteSpace E] {A W : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) {c : ℝ} (hc : 0 < c)
    (hW : ∀ u, c * ‖u‖ ^ 2 ≤ (inner ℂ u (W u)).re)
    (E₀ : ℝ) :
    ∃ Rz : E →L[ℂ] E,
      (A - Complex.I • W - (E₀ : ℂ) • (1 : E →L[ℂ] E)).comp Rz = 1 ∧
      Rz.comp (A - Complex.I • W - (E₀ : ℂ) • (1 : E →L[ℂ] E)) = 1 ∧ ‖Rz‖ ≤ c⁻¹ := by
  simpa using exists_resolvent_of_isAbsorbing (isAbsorbing_sub_I_smul hA hW)
    (z := (E₀ : ℂ)) (by simpa using hc)

end Resolvent

/-! ### Section 2: Optical potentials and the strict absorption deficit -/

section AbsorptionDeficit

/-- Real part `V_R = Re V` of an optical potential `V = V_R - i V_I`. -/
def opticalRe (V : R3 → ℂ) (y : R3) : ℝ := (V y).re

/-- Absorptive part `V_I = -Im V` of an optical potential `V = V_R - i V_I`. -/
def opticalIm (V : R3 → ℂ) (y : R3) : ℝ := -(V y).im

theorem optical_decomp (V : R3 → ℂ) (y : R3) :
    V y = (opticalRe V y : ℂ) - Complex.I * (opticalIm V y : ℂ) := by
  apply Complex.ext <;> simp [opticalRe, opticalIm]

/-- The Lippmann–Schwinger contrast `η = -V / k²` of the optical potential `V` at wavenumber `k`:
`(Δ + k² - V) u = 0` is `(Δ + k² (1 + η)) u = 0`. -/
def contrastOf (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (V : SupportedL2 X hX) :
    SupportedL2 X hX :=
  (-((k ^ 2 : ℝ) : ℂ)⁻¹) • V

theorem coeFn_contrastOf (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (V : SupportedL2 X hX) :
    ((contrastOf k V : SupportedL2 X hX) : L2R 3) =ᵐ[volume]
      fun y => -((k ^ 2 : ℝ) : ℂ)⁻¹ * (V : L2R 3) y := by
  change ((-((k ^ 2 : ℝ) : ℂ)⁻¹) • (V : L2R 3) : L2R 3) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (-((k ^ 2 : ℝ) : ℂ)⁻¹) (V : L2R 3)] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]

/-- `Im η = V_I / k²`: absorption `V_I ≥ 0` is the passive sign `Im η ≥ 0`. -/
theorem im_contrastOf_ae (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (V : SupportedL2 X hX) :
    ∀ᵐ y ∂(volume : Measure R3),
      (((contrastOf k V : SupportedL2 X hX) : L2R 3) y).im =
        opticalIm (V : L2R 3) y / k ^ 2 := by
  filter_upwards [coeFn_contrastOf k V] with y hy
  rw [hy, opticalIm, ← Complex.ofReal_inv, neg_mul, Complex.neg_im, Complex.im_ofReal_mul]
  ring

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

theorem integrable_im_mul_normSq (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun x => ((η : L2R 3) x).im * ‖u x‖ ^ 2) ((volume : Measure R3).restrict X) := by
  have hint : Integrable (fun x => (η : L2R 3) x * (conj (u x) * u x))
      ((volume : Measure R3).restrict X) := by
    refine integrable_eta_mul hXsub η (C := ‖u‖ * ‖u‖)
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
        (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [norm_coeFn_le_ae u] with x hx
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hx hx (norm_nonneg _) (norm_nonneg _)
  refine hint.im.congr (Eventually.of_forall fun x => ?_)
  simp only [RCLike.im_to_complex]
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_mul_ofReal]

/-- **Strict positivity of the absorbed power:** if `Im η ≥ 0` a.e. on `X` and `Im η > 0` on a
set of positive measure on which `u ≠ 0`, then `∫_X Im η |u|² > 0`. -/
theorem absorption_pos (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X)
    (hη : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) x).im)
    (hpos : 0 < (volume : Measure R3).restrict X {x | 0 < ((η : L2R 3) x).im ∧ u x ≠ 0}) :
    0 < ∫ x in X, ((η : L2R 3) x).im * ‖u x‖ ^ 2 := by
  have hnn : 0 ≤ᵐ[(volume : Measure R3).restrict X]
      fun x => ((η : L2R 3) x).im * ‖u x‖ ^ 2 := by
    filter_upwards [hη] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (integrable_im_mul_normSq hXsub η u)]
  refine hpos.trans_le (measure_mono fun x hx => ?_)
  obtain ⟨h1, h2⟩ := hx
  have : 0 < ‖u x‖ ^ 2 := by positivity
  exact (mul_pos h1 this).ne'

/-- **Absorption deficit identity** (optical theorem with an optical potential): extinction minus
radiated power is `k² / 4π` times the absorbed power `∫_X Im η |u|²`; with `η = -V / k²` this is
`(1 / 4π) ∫_X V_I |u|²`. -/
theorem extinction_sub_radiation_eq (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η u) :
    (farFieldAmplitude3D k η u d).im -
        k ^ 4 / (4 * Real.pi) * (radiationForm k X fun x => (η : L2R 3) x * u x).re =
      k ^ 2 / (4 * Real.pi) * ∫ x in X, ((η : L2R 3) x).im * ‖u x‖ ^ 2 := by
  rw [im_farField_forward_eq k hR hXsub η hu]
  ring

/-- The deficit in optical-potential form: for `η = -V / k²` (`k ≠ 0`),
`Im u_∞(d, d) - (k⁴ / 4π) Rad = (1 / 4π) ∫_X V_I |u|²`. -/
theorem extinction_sub_radiation_eq_opticalIm {k : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub (contrastOf k V) u) :
    (farFieldAmplitude3D k (contrastOf k V) u d).im -
        k ^ 4 / (4 * Real.pi) *
          (radiationForm k X fun x => ((contrastOf k V : SupportedL2 X hX) : L2R 3) x * u x).re =
      1 / (4 * Real.pi) * ∫ x in X, opticalIm (V : L2R 3) x * ‖u x‖ ^ 2 := by
  rw [extinction_sub_radiation_eq k hR hXsub _ hu]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hcongr : (fun x => (((contrastOf k V : SupportedL2 X hX) : L2R 3) x).im * ‖u x‖ ^ 2)
      =ᵐ[(volume : Measure R3).restrict X]
      fun x => (k ^ 2)⁻¹ * (opticalIm (V : L2R 3) x * ‖u x‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae (im_contrastOf_ae k V)] with x hx
    rw [hx]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul]
  field_simp

/-- **Strict absorption deficit in the optical theorem:** if `k ≠ 0`, `Im η ≥ 0` a.e. on `X`
(absorbing optical potential) and `Im η > 0` on a set of positive measure where the total field
`u ≠ 0`, then the extinction **strictly** exceeds the radiated power:
`(k⁴ / 4π) Rad < Im u_∞(d, d)`. -/
theorem strict_absorption_deficit {k : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η u)
    (hη : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) x).im)
    (hpos : 0 < (volume : Measure R3).restrict X {x | 0 < ((η : L2R 3) x).im ∧ u x ≠ 0}) :
    k ^ 4 / (4 * Real.pi) * (radiationForm k X fun x => (η : L2R 3) x * u x).re <
      (farFieldAmplitude3D k η u d).im := by
  have h := extinction_sub_radiation_eq k hR hXsub η hu
  have hA := absorption_pos hXsub η u hη hpos
  have hc : 0 < k ^ 2 / (4 * Real.pi) := by positivity
  nlinarith [mul_pos hc hA]

/-- **The deficit vanishes iff there is no absorption where the field lives:** for an absorbing
potential, `Im u_∞(d, d) = (k⁴ / 4π) Rad` iff `Im η |u|² = 0` a.e. on `X`. -/
theorem absorption_deficit_eq_zero_iff {k : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η u)
    (hη : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) x).im) :
    (farFieldAmplitude3D k η u d).im =
        k ^ 4 / (4 * Real.pi) * (radiationForm k X fun x => (η : L2R 3) x * u x).re ↔
      (fun x => ((η : L2R 3) x).im * ‖u x‖ ^ 2) =ᵐ[(volume : Measure R3).restrict X] 0 := by
  have h := extinction_sub_radiation_eq k hR hXsub η hu
  have hnn : 0 ≤ᵐ[(volume : Measure R3).restrict X]
      fun x => ((η : L2R 3) x).im * ‖u x‖ ^ 2 := by
    filter_upwards [hη] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  rw [← integral_eq_zero_iff_of_nonneg_ae hnn (integrable_im_mul_normSq hXsub η u)]
  have hc : k ^ 2 / (4 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro heq
    rw [heq, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc
  · intro h0
    rw [h0, mul_zero] at h
    linarith

/-- A priori bound `‖u‖_∞ ≤ (1 - ‖V‖)⁻¹` for Lippmann–Schwinger solutions when `‖V‖ < 1`. -/
theorem norm_le_of_norm_volumeOp_lt_one (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η u)
    (hV : ‖helmholtzVolumeOp k hX hR hXsub η‖ < 1) :
    ‖u‖ ≤ (1 - ‖helmholtzVolumeOp k hX hR hXsub η‖)⁻¹ := by
  set V := helmholtzVolumeOp k hX hR hXsub η
  have h1 : ‖u‖ ≤ 1 + ‖V‖ * ‖u‖ := by
    calc ‖u‖ = ‖incidentPlaneWave k d X + V u‖ := by rw [← hu]
      _ ≤ ‖incidentPlaneWave k d X‖ + ‖V u‖ := norm_add_le _ _
      _ ≤ 1 + ‖V‖ * ‖u‖ :=
        add_le_add (norm_incidentPlaneWave_le_one k d X) (V.le_opNorm u)
  rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The total field does not vanish in the subcritical regime:** if `‖V_{k,X}(η)‖ < 1`, then
`|u(x)| ≥ 1 - ‖V‖ / (1 - ‖V‖)` a.e. on `X` (positive when `‖V‖ < 1/2`). -/
theorem ae_norm_ge_of_norm_volumeOp_lt_one (k : ℝ) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η u)
    (hV : ‖helmholtzVolumeOp k hX hR hXsub η‖ < 1) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X),
      1 - ‖helmholtzVolumeOp k hX hR hXsub η‖ * (1 - ‖helmholtzVolumeOp k hX hR hXsub η‖)⁻¹ ≤
        ‖u x‖ := by
  set V := helmholtzVolumeOp k hX hR hXsub η
  have hub := norm_le_of_norm_volumeOp_lt_one k hR hXsub η hu hV
  have hVu : ‖V u‖ ≤ ‖V‖ * (1 - ‖V‖)⁻¹ :=
    (V.le_opNorm u).trans (mul_le_mul_of_nonneg_left hub (norm_nonneg _))
  have hu' : (u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => planeWaveFun k d x + V u x := by
    conv_lhs => rw [hu]
    filter_upwards [Lp.coeFn_add (incidentPlaneWave k d X) (V u),
      incidentPlaneWave_coeFn k d X] with x h1 h2
    rw [h1, Pi.add_apply, h2]
  filter_upwards [hu', norm_coeFn_le_ae (V u)] with x hx hVx
  have h1 : ‖planeWaveFun k d x‖ = 1 := norm_planeWaveFun k d x
  have h2 : ‖planeWaveFun k d x‖ - ‖V u x‖ ≤ ‖planeWaveFun k d x + V u x‖ := by
    have := norm_sub_le (planeWaveFun k d x + V u x) (V u x)
    rw [add_sub_cancel_right] at this
    linarith
  rw [hx]
  linarith

theorem lower_field_bound_pos {a : ℝ} (ha : a < 1 / 2) :
    0 < 1 - a * (1 - a)⁻¹ := by
  have h1 : 0 < 1 - a := by linarith
  rw [sub_pos, ← div_eq_mul_inv, div_lt_one h1]
  linarith

/-- **Strict deficit from absorption alone (subcritical regime):** if `‖V_{k,X}(η)‖ < 1/2`,
`k ≠ 0`, `Im η ≥ 0` a.e. on `X` and `Im η > 0` on a set of positive measure, then
`(k⁴ / 4π) Rad < Im u_∞(d, d)` for the Lippmann–Schwinger solution with any incidence `d`. -/
theorem strict_absorption_deficit_of_small {k : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) {d : R3} {u : LInfR3 X}
    (hu : u = incidentPlaneWave k d X + helmholtzVolumeOp k hX hR hXsub η u)
    (hV : ‖helmholtzVolumeOp k hX hR hXsub η‖ < 1 / 2)
    (hη : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) x).im)
    (hpos : 0 < (volume : Measure R3).restrict X {x | 0 < ((η : L2R 3) x).im}) :
    k ^ 4 / (4 * Real.pi) * (radiationForm k X fun x => (η : L2R 3) x * u x).re <
      (farFieldAmplitude3D k η u d).im := by
  refine strict_absorption_deficit hk hR hXsub η hu hη ?_
  set μX := (volume : Measure R3).restrict X
  have hb := lower_field_bound_pos hV
  have hne : ∀ᵐ x ∂μX, u x ≠ 0 := by
    filter_upwards [ae_norm_ge_of_norm_volumeOp_lt_one k hR hXsub η hu (by linarith)]
      with x hx
    exact norm_pos_iff.mp (hb.trans_le hx)
  have hz : μX {x | ¬ u x ≠ 0} = 0 := ae_iff.mp hne
  refine hpos.trans_le ?_
  calc μX {x | 0 < ((η : L2R 3) x).im}
      ≤ μX ({x | 0 < ((η : L2R 3) x).im ∧ u x ≠ 0} ∪ {x | ¬ u x ≠ 0}) := by
        refine measure_mono fun x hx => ?_
        by_cases h : u x ≠ 0
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
    _ ≤ μX {x | 0 < ((η : L2R 3) x).im ∧ u x ≠ 0} + μX {x | ¬ u x ≠ 0} := measure_union_le _ _
    _ = μX {x | 0 < ((η : L2R 3) x).im ∧ u x ≠ 0} := by rw [hz, add_zero]

end AbsorptionDeficit

/-! ### Section 3: A strictly absorbing ball witness -/

section BallWitness

/-- **Strictly absorbing ball witness:** on `X = closedBall 0 1`, for every `k ≠ 0` there is a
purely absorbing contrast `η = i t 1_X` (`t > 0`, so `V = -k² η` has `V_R = 0`, `V_I = k² t > 0`)
with `‖V_{k,X}(η)‖ < 1/2`, such that for every incidence `d` the Lippmann–Schwinger equation has
a unique solution and its extinction strictly exceeds its radiated power. -/
theorem exists_strictly_absorbing_ball_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ η : SupportedL2 (Metric.closedBall (0 : R3) 1) measurableSet_unitBall,
      (∀ᵐ x ∂((volume : Measure R3).restrict (Metric.closedBall (0 : R3) 1)),
        0 < ((η : L2R 3) x).im) ∧
      ‖helmholtzVolumeOp k measurableSet_unitBall one_pos (Set.Subset.refl _) η‖ < 1 / 2 ∧
      ∀ d : R3, ∃ u : LInfR3 (Metric.closedBall (0 : R3) 1),
        u = incidentPlaneWave k d (Metric.closedBall (0 : R3) 1) +
          helmholtzVolumeOp k measurableSet_unitBall one_pos (Set.Subset.refl _) η u ∧
        (∀ v : LInfR3 (Metric.closedBall (0 : R3) 1),
          v = incidentPlaneWave k d (Metric.closedBall (0 : R3) 1) +
            helmholtzVolumeOp k measurableSet_unitBall one_pos (Set.Subset.refl _) η v →
          v = u) ∧
        k ^ 4 / (4 * Real.pi) *
            (radiationForm k (Metric.closedBall (0 : R3) 1) fun x => (η : L2R 3) x * u x).re <
          (farFieldAmplitude3D k η u d).im := by
  set X := Metric.closedBall (0 : R3) 1
  have hXfin : volume X ≠ ⊤ := measure_closedBall_lt_top.ne
  have hXpos : 0 < volume X := by
    rw [volume_closedBall_R3 _ zero_le_one]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  set s := supportedIndicator X measurableSet_unitBall hXfin
  set M : ℝ := k ^ 2 * Real.sqrt (1 / (2 * Real.pi))
  have hM : 0 ≤ M := by positivity
  set t : ℝ := 1 / (4 * (M + 1) * (‖s‖ + 1))
  have ht : 0 < t := by positivity
  set η : SupportedL2 X measurableSet_unitBall := ((t : ℂ) * Complex.I) • s
  have hη_coe : ((η : SupportedL2 X measurableSet_unitBall) : L2R 3) =ᵐ[volume]
      fun x => (t : ℂ) * Complex.I * X.indicator (fun _ => (1 : ℂ)) x := by
    change (((t : ℂ) * Complex.I) • (s : L2R 3) : L2R 3) =ᵐ[volume] _
    have hs : ((s : SupportedL2 X measurableSet_unitBall) : L2R 3) =ᵐ[volume]
        X.indicator fun _ => (1 : ℂ) :=
      (memLp_indicator_const 2 measurableSet_unitBall.nullMeasurableSet (1 : ℂ)
        (Or.inr hXfin)).coeFn_toLp
    filter_upwards [Lp.coeFn_smul ((t : ℂ) * Complex.I) (s : L2R 3), hs] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  have him : ∀ᵐ x ∂((volume : Measure R3).restrict X), ((η : L2R 3) x).im = t := by
    filter_upwards [ae_restrict_of_ae hη_coe, ae_restrict_mem measurableSet_unitBall]
      with x hx hxX
    rw [hx, Set.indicator_of_mem hxX]
    simp
  have hηnorm : ‖η‖ = t * ‖s‖ := by
    change ‖((t : ℂ) * Complex.I) • s‖ = _
    rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, mul_one]
  have hV : ‖helmholtzVolumeOp k measurableSet_unitBall one_pos (Set.Subset.refl _) η‖ <
      1 / 2 := by
    refine (norm_helmholtzVolumeOp_le k measurableSet_unitBall one_pos _ η).trans_lt ?_
    rw [hηnorm]
    have hs0 : 0 ≤ ‖s‖ := norm_nonneg _
    have key : M * (t * ‖s‖) ≤ 1 / 4 := by
      have h1 : M * (t * ‖s‖) ≤ (M + 1) * (‖s‖ + 1) * t := by
        have : M * ‖s‖ ≤ (M + 1) * (‖s‖ + 1) := by nlinarith
        nlinarith
      have h2 : (M + 1) * (‖s‖ + 1) * t = 1 / 4 := by
        simp only [t]
        field_simp
      linarith
    change M * (t * ‖s‖) < 1 / 2
    linarith
  have hpos : 0 < (volume : Measure R3).restrict X {x | 0 < ((η : L2R 3) x).im} := by
    have hz : (volume : Measure R3).restrict X {x | ¬ 0 < ((η : L2R 3) x).im} = 0 := by
      refine ae_iff.mp ?_
      filter_upwards [him] with x hx
      rw [hx]
      exact ht
    have huniv : (volume : Measure R3).restrict X Set.univ ≤
        (volume : Measure R3).restrict X {x | 0 < ((η : L2R 3) x).im} := by
      calc (volume : Measure R3).restrict X Set.univ
          ≤ (volume : Measure R3).restrict X
              ({x | 0 < ((η : L2R 3) x).im} ∪ {x | ¬ 0 < ((η : L2R 3) x).im}) := by
            refine measure_mono fun x _ => ?_
            by_cases h : 0 < ((η : L2R 3) x).im
            · exact Or.inl h
            · exact Or.inr h
        _ ≤ _ := measure_union_le _ _
        _ = _ := by rw [hz, add_zero]
    rw [Measure.restrict_apply_univ] at huniv
    exact hXpos.trans_le huniv
  have hpos' : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) x).im := by
    filter_upwards [him] with x hx
    rw [hx]
    exact ht.le
  obtain ⟨sol, hsol, huniq⟩ := exists_unique_solution_of_norm_lt_one k one_pos
    (Set.Subset.refl _) η (by linarith)
  refine ⟨η, ?_, hV, fun d => ⟨sol d, hsol d, fun v hv => huniq d v hv, ?_⟩⟩
  · filter_upwards [him] with x hx
    rw [hx]
    exact ht
  · exact strict_absorption_deficit_of_small hk one_pos (Set.Subset.refl _) η (hsol d) hV hpos'
      hpos

end BallWitness

/-! ### Section 4: Born-level separate recovery of `V_R` and `V_I` -/

section BornSeparation

/-- Truncated Fourier transform `𝒯_X g(ξ) = ∫_X e^{-i⟨y, ξ⟩} g(y) dy`. -/
def xTransform (X : Set R3) (g : R3 → ℂ) (ξ : R3) : ℂ :=
  ∫ y in X, Complex.exp (-(Complex.I * (⟪y, ξ⟫ : ℂ))) * g y

/-- Born (first-order) far field at wavenumber `k` of the optical potential `V`: the far field of
the incident wave `u₀ᵈ` scattered once by the contrast `η = -V / k²`. -/
def bornFarField (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (V : SupportedL2 X hX)
    (d θ : R3) : ℂ :=
  farFieldAmplitude3D k (contrastOf k V) (incidentPlaneWave k d X) θ

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

theorem norm_exp_neg_I_inner (y ξ : R3) :
    ‖Complex.exp (-(Complex.I * (⟪y, ξ⟫ : ℂ)))‖ = 1 := by
  have : -(Complex.I * (⟪y, ξ⟫ : ℂ)) = ((-⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem continuous_exp_neg_I_inner (ξ : R3) :
    Continuous fun y : R3 => Complex.exp (-(Complex.I * (⟪y, ξ⟫ : ℂ))) := by
  fun_prop

theorem integrable_exp_mul {g : R3 → ℂ}
    (hg : Integrable g ((volume : Measure R3).restrict X)) (ξ : R3) :
    Integrable (fun y => Complex.exp (-(Complex.I * (⟪y, ξ⟫ : ℂ))) * g y)
      ((volume : Measure R3).restrict X) :=
  hg.bdd_mul (c := 1) (continuous_exp_neg_I_inner ξ).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_exp_neg_I_inner y ξ).le)

theorem integrable_conj_coe (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX) :
    Integrable (fun y => conj ((V : L2R 3) y)) ((volume : Measure R3).restrict X) :=
  integrable_conj_of_integrable (integrable_eta hXsub V)

/-- **Born far field = truncated Fourier transform of the potential:**
`u_∞^B(θ̂; d) = -(1/4π) 𝒯_X V(k(θ̂ - d))` for `k ≠ 0`. -/
theorem bornFarField_eq_transform {k : ℝ} (hk : k ≠ 0) (V : SupportedL2 X hX) (d θ : R3) :
    bornFarField k V d θ =
      ((-(4 * Real.pi)⁻¹ : ℝ) : ℂ) * xTransform X (V : L2R 3) (k • (θ - d)) := by
  unfold bornFarField farFieldAmplitude3D xTransform
  have hcongr : (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) *
      (((contrastOf k V : SupportedL2 X hX) : L2R 3) y * incidentPlaneWave k d X y))
      =ᵐ[(volume : Measure R3).restrict X]
      fun y => -((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-(Complex.I * (⟪y, k • (θ - d)⟫ : ℂ))) * (V : L2R 3) y) := by
    filter_upwards [ae_restrict_of_ae (coeFn_contrastOf k V), incidentPlaneWave_coeFn k d X]
      with y h1 h2
    rw [h1, h2, planeWaveFun]
    have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (⟪y, d⟫ : ℂ)) =
        Complex.exp (-(Complex.I * (⟪y, k • (θ - d)⟫ : ℂ))) := by
      rw [← Complex.exp_add, real_inner_smul_right, inner_sub_right]
      congr 1
      push_cast
      ring
    rw [← hexp]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul, ← mul_assoc]
  congr 1
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk
  have hpi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * Real.pi : ℝ) ≠ 0)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp

theorem conj_xTransform_neg (g : R3 → ℂ) (ξ : R3) :
    conj (xTransform X g (-ξ)) = xTransform X (fun y => conj (g y)) ξ := by
  unfold xTransform
  rw [← integral_conj]
  congr 1
  funext y
  rw [map_mul, ← Complex.exp_conj, inner_neg_right]
  congr 2
  simp [Complex.conj_ofReal]

theorem ofReal_opticalRe (V : R3 → ℂ) (y : R3) :
    (opticalRe V y : ℂ) = (V y + conj (V y)) / 2 := by
  rw [opticalRe, Complex.re_eq_add_conj]

theorem ofReal_opticalIm (V : R3 → ℂ) (y : R3) :
    (opticalIm V y : ℂ) = Complex.I * (V y - conj (V y)) / 2 := by
  apply Complex.ext <;> simp [opticalIm, Complex.conj_re, Complex.conj_im]

/-- `𝒯 V_R(ξ) = (𝒯V(ξ) + conj 𝒯V(-ξ)) / 2`: `V_R` real makes its transform Hermitian. -/
theorem xTransform_opticalRe (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX)
    (ξ : R3) :
    xTransform X (fun y => (opticalRe (V : L2R 3) y : ℂ)) ξ =
      (xTransform X (V : L2R 3) ξ + conj (xTransform X (V : L2R 3) (-ξ))) / 2 := by
  rw [conj_xTransform_neg]
  unfold xTransform
  rw [← integral_add (integrable_exp_mul (integrable_eta hXsub V) ξ)
    (integrable_exp_mul (integrable_conj_coe hXsub V) ξ), ← integral_div]
  congr 1
  funext y
  simp only [ofReal_opticalRe]
  ring

/-- `𝒯 V_I(ξ) = i (𝒯V(ξ) - conj 𝒯V(-ξ)) / 2`. -/
theorem xTransform_opticalIm (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX)
    (ξ : R3) :
    xTransform X (fun y => (opticalIm (V : L2R 3) y : ℂ)) ξ =
      Complex.I * (xTransform X (V : L2R 3) ξ - conj (xTransform X (V : L2R 3) (-ξ))) / 2 := by
  rw [conj_xTransform_neg]
  unfold xTransform
  rw [← integral_sub (integrable_exp_mul (integrable_eta hXsub V) ξ)
    (integrable_exp_mul (integrable_conj_coe hXsub V) ξ), ← integral_const_mul,
    ← integral_div]
  congr 1
  funext y
  simp only [ofReal_opticalIm]
  ring

theorem smul_sub_swap (k : ℝ) (θ d : R3) : k • (d - θ) = -(k • (θ - d)) := by
  rw [← smul_neg, neg_sub]

/-- **Closed-form separate recovery of `V_R`** from a Born datum and its transmitter/receiver
swap: `𝒯V_R(k(θ̂ - d)) = -2π (u_∞^B(θ̂; d) + conj u_∞^B(d; θ̂))`. -/
theorem transform_opticalRe_eq_born {k : ℝ} (hk : k ≠ 0)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX) (θ d : R3) :
    xTransform X (fun y => (opticalRe (V : L2R 3) y : ℂ)) (k • (θ - d)) =
      -(2 * Real.pi : ℂ) * (bornFarField k V d θ + conj (bornFarField k V θ d)) := by
  rw [xTransform_opticalRe hXsub V, bornFarField_eq_transform hk, bornFarField_eq_transform hk,
    smul_sub_swap k θ d, map_mul, Complex.conj_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Closed-form separate recovery of `V_I`:**
`𝒯V_I(k(θ̂ - d)) = -2πi (u_∞^B(θ̂; d) - conj u_∞^B(d; θ̂))`. -/
theorem transform_opticalIm_eq_born {k : ℝ} (hk : k ≠ 0)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX) (θ d : R3) :
    xTransform X (fun y => (opticalIm (V : L2R 3) y : ℂ)) (k • (θ - d)) =
      -(2 * Real.pi : ℂ) * Complex.I *
        (bornFarField k V d θ - conj (bornFarField k V θ d)) := by
  rw [xTransform_opticalIm hXsub V, bornFarField_eq_transform hk, bornFarField_eq_transform hk,
    smul_sub_swap k θ d, map_mul, Complex.conj_ofReal]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Linear stability of the `V_R` recovery:** for two optical potentials,
`|𝒯(V_R - V_R')(ξ)| ≤ 2π (|Δu_∞^B(θ̂; d)| + |Δu_∞^B(d; θ̂)|)`, `ξ = k(θ̂ - d)`. -/
theorem norm_transform_opticalRe_sub_le {k : ℝ} (hk : k ≠ 0)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V₁ V₂ : SupportedL2 X hX) (θ d : R3) :
    ‖xTransform X (fun y => (opticalRe (V₁ : L2R 3) y : ℂ)) (k • (θ - d)) -
        xTransform X (fun y => (opticalRe (V₂ : L2R 3) y : ℂ)) (k • (θ - d))‖ ≤
      2 * Real.pi * (‖bornFarField k V₁ d θ - bornFarField k V₂ d θ‖ +
        ‖bornFarField k V₁ θ d - bornFarField k V₂ θ d‖) := by
  rw [transform_opticalRe_eq_born hk hXsub, transform_opticalRe_eq_born hk hXsub]
  have heq : -(2 * Real.pi : ℂ) * (bornFarField k V₁ d θ + conj (bornFarField k V₁ θ d)) -
      -(2 * Real.pi : ℂ) * (bornFarField k V₂ d θ + conj (bornFarField k V₂ θ d)) =
      -(2 * Real.pi : ℂ) * ((bornFarField k V₁ d θ - bornFarField k V₂ d θ) +
        conj (bornFarField k V₁ θ d - bornFarField k V₂ θ d)) := by
    rw [map_sub]; ring
  rw [heq, norm_mul, norm_neg]
  have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi]
  gcongr
  exact (norm_add_le _ _).trans (by rw [Complex.norm_conj])

/-- **Linear stability of the `V_I` recovery:**
`|𝒯(V_I - V_I')(ξ)| ≤ 2π (|Δu_∞^B(θ̂; d)| + |Δu_∞^B(d; θ̂)|)`. -/
theorem norm_transform_opticalIm_sub_le {k : ℝ} (hk : k ≠ 0)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V₁ V₂ : SupportedL2 X hX) (θ d : R3) :
    ‖xTransform X (fun y => (opticalIm (V₁ : L2R 3) y : ℂ)) (k • (θ - d)) -
        xTransform X (fun y => (opticalIm (V₂ : L2R 3) y : ℂ)) (k • (θ - d))‖ ≤
      2 * Real.pi * (‖bornFarField k V₁ d θ - bornFarField k V₂ d θ‖ +
        ‖bornFarField k V₁ θ d - bornFarField k V₂ θ d‖) := by
  rw [transform_opticalIm_eq_born hk hXsub, transform_opticalIm_eq_born hk hXsub]
  have heq : -(2 * Real.pi : ℂ) * Complex.I *
        (bornFarField k V₁ d θ - conj (bornFarField k V₁ θ d)) -
      -(2 * Real.pi : ℂ) * Complex.I *
        (bornFarField k V₂ d θ - conj (bornFarField k V₂ θ d)) =
      -(2 * Real.pi : ℂ) * Complex.I * ((bornFarField k V₁ d θ - bornFarField k V₂ d θ) -
        conj (bornFarField k V₁ θ d - bornFarField k V₂ θ d)) := by
    rw [map_sub]; ring
  rw [heq, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one]
  have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi]
  gcongr
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_conj])

/-- **Born optical theorem for an optical potential:** the forward Born amplitude measures the
total absorption, `Im u_∞^B(d; d) = (1/4π) ∫_X V_I`, nonnegative when `V_I ≥ 0`. -/
theorem im_bornFarField_forward {k : ℝ} (hk : k ≠ 0) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (V : SupportedL2 X hX) (d : R3) :
    (bornFarField k V d d).im = (4 * Real.pi)⁻¹ * ∫ x in X, opticalIm (V : L2R 3) x := by
  rw [bornFarField_eq_transform hk, sub_self, smul_zero, Complex.im_ofReal_mul]
  have hx : xTransform X (V : L2R 3) 0 = ∫ x in X, (V : L2R 3) x := by
    unfold xTransform
    congr 1
    funext y
    simp
  have him : (∫ x in X, (V : L2R 3) x).im = ∫ x in X, ((V : L2R 3) x).im := by
    simpa using (integral_im (integrable_eta hXsub V)).symm
  rw [hx, him]
  simp only [opticalIm, integral_neg]
  ring

theorem im_bornFarField_forward_nonneg {k : ℝ} (hk : k ≠ 0)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V : SupportedL2 X hX)
    (hV : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ opticalIm (V : L2R 3) x) (d : R3) :
    0 ≤ (bornFarField k V d d).im := by
  rw [im_bornFarField_forward hk hXsub V d]
  exact mul_nonneg (by positivity) (integral_nonneg_of_ae hV)

/-- `𝒯_X g(ξ) = 𝓕(1_X g)(ξ / 2π)`. -/
theorem xTransform_eq_fourier (hX : MeasurableSet X) (g : R3 → ℂ) (ξ : R3) :
    xTransform X g ξ = 𝓕 (X.indicator g) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq, xTransform, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      real_inner_smul_right]
    congr 1
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  · simp [Set.indicator_of_notMem hx]

/-- Every momentum transfer `ξ ∈ ℝ³` is `k(θ̂ - d)` for some `k > 0` and unit `θ̂`, `d`. -/
theorem exists_wavenumber_directions (ξ : R3) :
    ∃ k : ℝ, 0 < k ∧ ∃ θ d : R3, ‖θ‖ = 1 ∧ ‖d‖ = 1 ∧ k • (θ - d) = ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨1, one_pos, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1, ?_, ?_, ?_⟩ <;>
      simp
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    refine ⟨‖ξ‖ / 2, by positivity, ‖ξ‖⁻¹ • ξ, -(‖ξ‖⁻¹ • ξ), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]
      field_simp
      simp

/-- **Multi-frequency Born uniqueness, with `V_R` and `V_I` recovered separately:** if two optical
potentials have the same Born far field for every `k > 0` and all unit `θ̂`, `d`, then
`V_R = V_R'` and `V_I = V_I'` a.e. on `X`. -/
theorem born_separate_uniqueness (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (V₁ V₂ : SupportedL2 X hX)
    (hdata : ∀ k : ℝ, 0 < k → ∀ θ d : R3, ‖θ‖ = 1 → ‖d‖ = 1 →
      bornFarField k V₁ d θ = bornFarField k V₂ d θ) :
    opticalRe (V₁ : L2R 3) =ᵐ[(volume : Measure R3).restrict X] opticalRe (V₂ : L2R 3) ∧
      opticalIm (V₁ : L2R 3) =ᵐ[(volume : Measure R3).restrict X] opticalIm (V₂ : L2R 3) := by
  have hT : ∀ ξ : R3, xTransform X (V₁ : L2R 3) ξ = xTransform X (V₂ : L2R 3) ξ := by
    intro ξ
    obtain ⟨k, hk, θ, d, hθ, hd, rfl⟩ := exists_wavenumber_directions ξ
    have h := hdata k hk θ d hθ hd
    rw [bornFarField_eq_transform hk.ne', bornFarField_eq_transform hk.ne'] at h
    have hc : ((-(4 * Real.pi)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have : (-(4 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (4 * Real.pi)⁻¹ := by positivity
        linarith
      exact_mod_cast this
    exact mul_left_cancel₀ hc h
  set F₁ : R3 → ℂ := X.indicator (V₁ : L2R 3)
  set F₂ : R3 → ℂ := X.indicator (V₂ : L2R 3)
  have hF : ∀ ζ : R3, 𝓕 F₁ ζ = 𝓕 F₂ ζ := by
    intro ζ
    have h := hT ((2 * Real.pi) • ζ)
    rw [xTransform_eq_fourier hX, xTransform_eq_fourier hX, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul] at h
    exact h
  have h1_int : Integrable F₁ volume :=
    (integrable_indicator_iff hX).mpr (integrable_eta hXsub V₁)
  have h2_int : Integrable F₂ volume :=
    (integrable_indicator_iff hX).mpr (integrable_eta hXsub V₂)
  have h1_L2 : MemLp F₁ 2 volume := (Lp.memLp (V₁ : L2R 3)).indicator hX.nullMeasurableSet
  have h2_L2 : MemLp F₂ 2 volume := (Lp.memLp (V₂ : L2R 3)).indicator hX.nullMeasurableSet
  have hLp_fourier_eq : (𝓕 (h1_L2.toLp F₁) : L2R 3) = 𝓕 (h2_L2.toLp F₂) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd h1_int h1_L2, fourier_ae_eq_L2_Rd h2_int h2_L2]
      with ζ h1 h2
    rw [← h1, ← h2, hF ζ]
  have hLp_eq : h1_L2.toLp F₁ = h2_L2.toLp F₂ :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective hLp_fourier_eq
  have hae_vol : F₁ =ᵐ[volume] F₂ := by
    filter_upwards [h1_L2.coeFn_toLp, h2_L2.coeFn_toLp, (Lp.ext_iff.mp hLp_eq)]
      with x hx1 hx2 hxeq
    rw [← hx1, ← hx2, hxeq]
  have hV : (V₁ : L2R 3) =ᵐ[(volume : Measure R3).restrict X] (V₂ : L2R 3) := by
    filter_upwards [ae_restrict_of_ae hae_vol, ae_restrict_mem hX] with x hx hxX
    simpa only [F₁, F₂, Set.indicator_of_mem hxX] using hx
  refine ⟨?_, ?_⟩ <;> filter_upwards [hV] with x hx <;> simp [opticalRe, opticalIm, hx]

end BornSeparation

end MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D
