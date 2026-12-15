/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Holder
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Linear sampling / range test for 3D inverse obstacle (volume contrast) scattering

Track E, rung E1. For a bounded measurable scatterer `X ⊆ closedBall 0 R ⊂ ℝ³` and wavenumber `k`,
with plane waves `u_θ(y) = e^{i k ⟨y, θ⟩}` and point-source far fields `φ_z(ω) = e^{-i k ⟨z, ω⟩}`:

## Main results

1. **Far-field operator and its factorization `F = H* T H` (`farFieldAdj`, `herglotzOp`,
   `herglotzOp_eq_integral`, `farFieldOp_factorization`, `farFieldMatrix_factorization`)**:
   on any finite measure space `(Ω, μ)` of directions (`S²` with surface measure, or `Fin N` with
   counting measure) `H* : L²(X) → L²(Ω)`, `(H* f)(ω) = ∫_X e^{-i k ⟨y, ω⟩} f(y) dy`, is bounded,
   its adjoint is the Herglotz operator `H g = ∫ g(θ) u_θ dμ(θ)`, and for every bounded middle
   factor `T` on `L²(X)` the operator `H* T H` is the integral operator with kernel
   `A_T(ω, θ) = ⟪u_ω, T u_θ⟫`. For `N` angles this is the `N × N` far-field matrix.
2. **Middle factors (`contrastOp`, `bornContrastOp`, `farFieldKernel_born`, `lsContrastOp`,
   `lsContrastOp_factorization`)**: the Born factor `T_B = (k² / 4π) M_η` (`η ∈ L^∞(X)`) has the
   first-order far-field pattern as kernel; the Lippmann–Schwinger factor `T_η = M_η (I - K M_η)⁻¹`
   (any bounded volume potential `K` on `L²(X)` with `‖K M_η‖ < 1`) has the nonlinear far field
   `∫_X e^{-i k ⟨y, ω⟩} η u_θ` as kernel, where `u_θ = u_θ^inc + K (η u_θ)`.
3. **Sign structure (`im_inner_contrastOp_nonneg`, `re_inner_contrastOp_nonneg`,
   `isSelfAdjoint_contrastOp`, `born_farFieldOp_sign`)**: absorbing contrast (`Im η ≥ 0`) gives
   `Im ⟪g, F g⟫ ≥ 0`; a signed real contrast gives a self-adjoint (hence normal) `F`; a real
   nonnegative contrast gives in addition `Re ⟪g, F g⟫ ≥ 0`.
4. **Range test, interior (`pointSource_mem_farFieldRange`, `linearSampling_interior`)**: if a
   ball `closedBall z ε ⊆ X`, then `φ_z = H* f` for an explicit constant density on a smaller ball
   (translation + reflection invariance of the ball far field, nonvanishing for `|k| ε < 1`).
5. **Range test, exterior (`densityFarField_ne_pointSource_of_separated`,
   `pointSource_not_mem_farFieldRange`, `linearSampling_exterior`)**: if `z` is strictly separated
   from `X` by a hyperplane, `φ_z` is the far field of **no** integrable density on `X`, even on
   one open arc of a great circle, so `F g = φ_z` has no solution for any middle factor `T`.
   Proof: both sides continue to entire functions along the complexified great circle
   `τ ↦ cos τ • a + sin τ • b`, and at `τ = i s` their growth rates `e^{k sinh s · M}` versus
   `e^{k sinh s · ⟪z, b⟫}` differ.
6. **Convex scatterers (`convex_farFieldRange_test`)**: for closed convex bounded `X` the test is
   exact off the boundary: `z ∈ interior X` ⇒ in range, `z ∉ X` ⇒ not in range.
7. **Witness (`linearSampling_unitBall_witness`)**: unit ball, `k = 1`, `η ≡ 1`.

## Scope (what is not claimed)

* The exterior direction is proved for points **outside the closed convex hull** of `X`
  (hyperplane-separated). For non-convex `X`, points in `conv X \ X` need Rellich's lemma and
  unique continuation, which are not formalized here.
* Kirsch's linear sampling *approximate* statement (`‖g_ε‖ → ∞` for near-solutions) and the
  `F#` factorization-method range identity `Range (F#^{1/2}) = Range (H*)` are not proved; the
  exact range statements above are their common core.
* The Lippmann–Schwinger middle factor takes the volume potential `K` on `L²(X)` as a parameter
  (main's Helmholtz volume operator acts on `L^∞(X)`); sign structure is proved for Born `T_B`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace _root_.InnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-! ### Section 1: far fields of densities and of point sources -/

section FarFieldOfDensity

/-- Far field of a volume source density `f` supported on `X`:
`ω ↦ ∫_{y ∈ X} e^{-i k ⟨y, ω⟩} f(y) dy`. -/
def densityFarField (k : ℝ) (X : Set R3) (f : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ y in X, planeWaveFun (-k) ω y * f y

/-- Far field of the outgoing point source at `z` (the linear-sampling test function):
`φ_z(ω) = e^{-i k ⟨z, ω⟩}`. -/
def pointSourceFarField (k : ℝ) (z ω : R3) : ℂ :=
  planeWaveFun (-k) ω z

theorem planeWaveFun_neg_eq_conj (k : ℝ) (θ x : R3) :
    planeWaveFun (-k) θ x = (starRingEnd ℂ) (planeWaveFun k θ x) := by
  unfold planeWaveFun
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

/-- Complexified far field of a density along the great circle `τ ↦ cos τ • a + sin τ • b`. -/
def circleFarField (k : ℝ) (X : Set R3) (f : R3 → ℂ) (a b : R3) (τ : ℂ) : ℂ :=
  ∫ y in X, Complex.exp (Complex.I * (-k : ℝ) *
    (Complex.cos τ * (⟪y, a⟫ : ℂ) + Complex.sin τ * (⟪y, b⟫ : ℂ))) * f y

/-- Complexified point-source far field along the same great circle. -/
def circlePointSource (k : ℝ) (z a b : R3) (τ : ℂ) : ℂ :=
  Complex.exp (Complex.I * (-k : ℝ) *
    (Complex.cos τ * (⟪z, a⟫ : ℂ) + Complex.sin τ * (⟪z, b⟫ : ℂ)))

theorem planeWaveFun_circle (k : ℝ) (a b y : R3) (t : ℝ) :
    planeWaveFun (-k) (Real.cos t • a + Real.sin t • b) y =
      Complex.exp (Complex.I * (-k : ℝ) *
        (Complex.cos t * (⟪y, a⟫ : ℂ) + Complex.sin t * (⟪y, b⟫ : ℂ))) := by
  unfold planeWaveFun
  congr 1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  push_cast
  ring

theorem circleFarField_ofReal (k : ℝ) (X : Set R3) (f : R3 → ℂ) (a b : R3) (t : ℝ) :
    circleFarField k X f a b t = densityFarField k X f (Real.cos t • a + Real.sin t • b) := by
  unfold circleFarField densityFarField
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [planeWaveFun_circle]

theorem circlePointSource_ofReal (k : ℝ) (z a b : R3) (t : ℝ) :
    circlePointSource k z a b t = pointSourceFarField k z (Real.cos t • a + Real.sin t • b) := by
  unfold circlePointSource pointSourceFarField
  rw [planeWaveFun_circle]

theorem norm_cos_le_exp_norm (τ : ℂ) : ‖Complex.cos τ‖ ≤ Real.exp ‖τ‖ := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (τ * Complex.I)‖ ≤ Real.exp ‖τ‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
  have h2 : ‖Complex.exp (-τ * Complex.I)‖ ≤ Real.exp ‖τ‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
  calc ‖(Complex.exp (τ * Complex.I) + Complex.exp (-τ * Complex.I)) / 2‖
      ≤ (‖Complex.exp (τ * Complex.I)‖ + ‖Complex.exp (-τ * Complex.I)‖) / 2 := by
        rw [norm_div]; simp only [Complex.norm_ofNat]
        gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp ‖τ‖ + Real.exp ‖τ‖) / 2 := by gcongr
    _ = Real.exp ‖τ‖ := by ring

theorem norm_sin_le_exp_norm (τ : ℂ) : ‖Complex.sin τ‖ ≤ Real.exp ‖τ‖ := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (τ * Complex.I)‖ ≤ Real.exp ‖τ‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
  have h2 : ‖Complex.exp (-τ * Complex.I)‖ ≤ Real.exp ‖τ‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simp))
  calc ‖(Complex.exp (-τ * Complex.I) - Complex.exp (τ * Complex.I)) * Complex.I / 2‖
      ≤ (‖Complex.exp (-τ * Complex.I)‖ + ‖Complex.exp (τ * Complex.I)‖) / 2 := by
        rw [norm_div, norm_mul]; simp only [Complex.norm_ofNat, Complex.norm_I, mul_one]
        gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp ‖τ‖ + Real.exp ‖τ‖) / 2 := by gcongr
    _ = Real.exp ‖τ‖ := by ring

end FarFieldOfDensity

/-! ### Section 2: analytic continuation along a great circle and the exterior range test -/

section ExteriorRangeTest

/-- Uniform bound on the complexified phase along a great circle. -/
theorem norm_circlePhase_le (k : ℝ) {τ : ℂ} {ρ R : ℝ} (hc : ‖Complex.cos τ‖ ≤ ρ)
    (hs : ‖Complex.sin τ‖ ≤ ρ) {y a b : R3} (hy : ‖y‖ ≤ R) :
    ‖Complex.I * (-k : ℝ) * (Complex.cos τ * (⟪y, a⟫ : ℂ) + Complex.sin τ * (⟪y, b⟫ : ℂ))‖ ≤
      |k| * (ρ * (‖a‖ * R) + ρ * (‖b‖ * R)) := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hc
  have hA : ‖(⟪y, a⟫ : ℂ)‖ ≤ ‖a‖ * R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |⟪y, a⟫| ≤ ‖y‖ * ‖a‖ := abs_real_inner_le_norm y a
      _ ≤ R * ‖a‖ := by gcongr
      _ = ‖a‖ * R := mul_comm _ _
  have hB : ‖(⟪y, b⟫ : ℂ)‖ ≤ ‖b‖ * R := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc |⟪y, b⟫| ≤ ‖y‖ * ‖b‖ := abs_real_inner_le_norm y b
      _ ≤ R * ‖b‖ := by gcongr
      _ = ‖b‖ * R := mul_comm _ _
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  gcongr
  calc ‖Complex.cos τ * (⟪y, a⟫ : ℂ) + Complex.sin τ * (⟪y, b⟫ : ℂ)‖
      ≤ ‖Complex.cos τ‖ * ‖(⟪y, a⟫ : ℂ)‖ + ‖Complex.sin τ‖ * ‖(⟪y, b⟫ : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ ρ * (‖a‖ * R) + ρ * (‖b‖ * R) := by gcongr

/-- **The complexified far field of an integrable density is entire along every great circle.** -/
theorem differentiable_circleFarField (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ} (hf : IntegrableOn f X) (a b : R3) :
    Differentiable ℂ (circleFarField k X f a b) := by
  intro τ₀
  set μ : Measure R3 := (volume : Measure R3).restrict X
  set ρ : ℝ := Real.exp (‖τ₀‖ + 1)
  set D : ℝ := |k| * (ρ * (‖a‖ * R) + ρ * (‖b‖ * R))
  let E : ℂ → R3 → ℂ := fun τ y =>
    Complex.I * (-k : ℝ) * (Complex.cos τ * (⟪y, a⟫ : ℂ) + Complex.sin τ * (⟪y, b⟫ : ℂ))
  let E' : ℂ → R3 → ℂ := fun τ y =>
    Complex.I * (-k : ℝ) * (-Complex.sin τ * (⟪y, a⟫ : ℂ) + Complex.cos τ * (⟪y, b⟫ : ℂ))
  let F : ℂ → R3 → ℂ := fun τ y => Complex.exp (E τ y) * f y
  let F' : ℂ → R3 → ℂ := fun τ y => Complex.exp (E τ y) * E' τ y * f y
  have hρ : ∀ τ ∈ ball τ₀ 1, ‖Complex.cos τ‖ ≤ ρ ∧ ‖Complex.sin τ‖ ≤ ρ := by
    intro τ hτ
    have hτn : ‖τ‖ ≤ ‖τ₀‖ + 1 := by
      have := mem_ball_iff_norm.mp hτ
      calc ‖τ‖ = ‖τ₀ + (τ - τ₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖τ₀‖ + ‖τ - τ₀‖ := norm_add_le _ _
        _ ≤ ‖τ₀‖ + 1 := by linarith
    exact ⟨(norm_cos_le_exp_norm τ).trans (Real.exp_le_exp.mpr hτn),
      (norm_sin_le_exp_norm τ).trans (Real.exp_le_exp.mpr hτn)⟩
  have hE : ∀ τ ∈ ball τ₀ 1, ∀ y ∈ X, ‖E τ y‖ ≤ D := fun τ hτ y hy =>
    norm_circlePhase_le k (hρ τ hτ).1 (hρ τ hτ).2 (by simpa using hXR hy)
  have hE' : ∀ τ ∈ ball τ₀ 1, ∀ y ∈ X, ‖E' τ y‖ ≤ D := by
    intro τ hτ y hy
    have hrw : E' τ y = Complex.I * (-k : ℝ) *
        (Complex.sin τ * (⟪y, -a⟫ : ℂ) + Complex.cos τ * (⟪y, b⟫ : ℂ)) := by
      simp only [E', inner_neg_right]; push_cast; ring
    rw [hrw]
    have hA : ‖(⟪y, -a⟫ : ℂ)‖ ≤ ‖a‖ * R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |⟪y, -a⟫| ≤ ‖y‖ * ‖-a‖ := abs_real_inner_le_norm y (-a)
        _ ≤ R * ‖a‖ := by rw [norm_neg]; gcongr; simpa using hXR hy
        _ = ‖a‖ * R := mul_comm _ _
    have hB : ‖(⟪y, b⟫ : ℂ)‖ ≤ ‖b‖ * R := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |⟪y, b⟫| ≤ ‖y‖ * ‖b‖ := abs_real_inner_le_norm y b
        _ ≤ R * ‖b‖ := by gcongr; simpa using hXR hy
        _ = ‖b‖ * R := mul_comm _ _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    calc ‖Complex.sin τ * (⟪y, -a⟫ : ℂ) + Complex.cos τ * (⟪y, b⟫ : ℂ)‖
        ≤ ‖Complex.sin τ‖ * ‖(⟪y, -a⟫ : ℂ)‖ + ‖Complex.cos τ‖ * ‖(⟪y, b⟫ : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ ρ * (‖a‖ * R) + ρ * (‖b‖ * R) := by
          have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
          gcongr
          · exact (hρ τ hτ).2
          · exact (hρ τ hτ).1
  have hcontE : ∀ τ, Continuous (fun y => Complex.exp (E τ y)) := fun τ => by
    simp only [E]; fun_prop
  have hcontE' : ∀ τ, Continuous (fun y => E' τ y) := fun τ => by
    simp only [E']; fun_prop
  have hmeasF : ∀ τ, AEStronglyMeasurable (F τ) μ := fun τ =>
    (hcontE τ).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable (F' τ₀) μ :=
    ((hcontE τ₀).aestronglyMeasurable.mul (hcontE' τ₀).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hexpE : ∀ τ ∈ ball τ₀ 1, ∀ y ∈ X, ‖Complex.exp (E τ y)‖ ≤ Real.exp D := by
    intro τ hτ y hy
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hE τ hτ y hy))
  have hint : Integrable (F τ₀) μ := by
    refine Integrable.mono' (hf.norm.const_mul (Real.exp D)) (hmeasF τ₀) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    simp only [F, norm_mul]
    gcongr
    exact hexpE τ₀ (mem_ball_self one_pos) y hy
  have hbound : ∀ᵐ y ∂μ, ∀ τ ∈ ball τ₀ 1, ‖F' τ y‖ ≤ Real.exp D * D * ‖f y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy τ hτ
    simp only [F', norm_mul]
    gcongr
    · exact hexpE τ hτ y hy
    · exact hE' τ hτ y hy
  have hdiff : ∀ᵐ y ∂μ, ∀ τ ∈ ball τ₀ 1, HasDerivAt (fun τ => F τ y) (F' τ y) τ := by
    refine Eventually.of_forall fun y τ _ => ?_
    have h1 := (((Complex.hasDerivAt_cos τ).mul_const (⟪y, a⟫ : ℂ)).add
      ((Complex.hasDerivAt_sin τ).mul_const (⟪y, b⟫ : ℂ))).const_mul
        (Complex.I * ((-k : ℝ) : ℂ))
    have h2 := h1.cexp.mul_const (f y)
    exact h2
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (ball_mem_nhds τ₀ one_pos) (Eventually.of_forall hmeasF) hint hmeasF' hbound
    ((hf.norm.const_mul _)) hdiff
  exact hmain.2.differentiableAt

theorem differentiable_circlePointSource (k : ℝ) (z a b : R3) :
    Differentiable ℂ (circlePointSource k z a b) := by
  unfold circlePointSource; fun_prop

/-- Real part of the great-circle phase at the purely imaginary parameter `τ = t i`. -/
theorem re_circlePhase_mul_I (k t A B : ℝ) :
    (Complex.I * ((-k : ℝ) : ℂ) * (Complex.cos (t * Complex.I) * (A : ℂ) +
      Complex.sin (t * Complex.I) * (B : ℂ))).re = k * Real.sinh t * B := by
  rw [Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.ofReal_neg, mul_neg, Complex.ofReal_cosh, Complex.ofReal_sinh, neg_mul,
    Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Complex.add_re, Complex.cosh_ofReal_re,
    Complex.cosh_ofReal_im, sub_zero, Complex.sinh_ofReal_im, mul_one, Complex.mul_im, add_zero,
    one_mul, zero_add, Complex.add_im, zero_sub, neg_neg, Complex.sinh_ofReal_re]
  ring

/-- **Exterior range test (core, limited aperture).** Let `X ⊆ closedBall 0 R` be measurable and let
`z` be strictly separated from `X` by the hyperplane `⟪·, b⟫ = M` (`⟪y, b⟫ ≤ M < ⟪z, b⟫` on `X`).
Then no integrable density `f` on `X` can reproduce the point-source far field `φ_z` on any open
arc `{cos t • a + sin t • b : |t| < ε}` of the great circle through `a` and `b`: the far field of
`f` and `φ_z` continue to entire functions of `t`, and along `t ∈ i ℝ` the first grows at most
like `exp (k sinh s · M)` while the second grows exactly like `exp (k sinh s · ⟪z, b⟫)`. -/
theorem densityFarField_ne_pointSource_of_separated {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hXR : X ⊆ closedBall (0 : R3) R) {f : R3 → ℂ}
    (hf : IntegrableOn f X) {a b z : R3} {M : ℝ} (hsep : ∀ y ∈ X, ⟪y, b⟫ ≤ M)
    (hz : M < ⟪z, b⟫) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Ioo (-ε) ε, densityFarField k X f (Real.cos t • a + Real.sin t • b) =
      pointSourceFarField k z (Real.cos t • a + Real.sin t • b)) : False := by
  have hFa : AnalyticOnNhd ℂ (circleFarField k X f a b) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_circleFarField k hX hXR hf a b)
  have hGa : AnalyticOnNhd ℂ (circlePointSource k z a b) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_circlePointSource k z a b)
  have hfreq : ∃ᶠ τ in 𝓝[≠] (0 : ℂ), circleFarField k X f a b τ = circlePointSource k z a b τ := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto 0)
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos hε) hε)] with t ht
    rw [circleFarField_ofReal, circlePointSource_ofReal]
    exact h t ht
  have hEq := hFa.eqOn_of_preconnected_of_frequently_eq hGa isPreconnected_univ (mem_univ 0) hfreq
  set L : ℝ := ∫ y in X, ‖f y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  set δ : ℝ := ⟪z, b⟫ - M
  have hδ : 0 < δ := sub_pos.mpr hz
  set t : ℝ := (L + 1) / (k * δ)
  have ht0 : 0 ≤ t := by positivity
  have hsinh : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht0
  have hks : 0 ≤ k * Real.sinh t := mul_nonneg hk.le hsinh
  -- the point source grows like `exp (k sinh t ⟪z, b⟫)`
  have hG : ‖circlePointSource k z a b (t * Complex.I)‖ = Real.exp (k * Real.sinh t * ⟪z, b⟫) := by
    unfold circlePointSource
    rw [Complex.norm_exp, re_circlePhase_mul_I]
  -- the density far field grows at most like `exp (k sinh t M) * L`
  have hF : ‖circleFarField k X f a b (t * Complex.I)‖ ≤ Real.exp (k * Real.sinh t * M) * L := by
    unfold circleFarField
    calc _ ≤ ∫ y in X, Real.exp (k * Real.sinh t * M) * ‖f y‖ := by
          refine norm_integral_le_of_norm_le (hf.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem hX] with y hy
          rw [norm_mul, Complex.norm_exp, re_circlePhase_mul_I]
          gcongr
          exact hsep y hy
      _ = Real.exp (k * Real.sinh t * M) * L := integral_const_mul _ _
  have hle : Real.exp (k * Real.sinh t * M) * Real.exp (k * Real.sinh t * δ) ≤
      Real.exp (k * Real.sinh t * M) * L := by
    rw [← Real.exp_add, ← mul_add, add_sub_cancel, ← hG, ← hEq (mem_univ _)]
    exact hF
  have hle2 := le_of_mul_le_mul_left hle (Real.exp_pos _)
  have hgrow : L + 1 ≤ k * Real.sinh t * δ := by
    have h1 : t ≤ Real.sinh t := Real.self_le_sinh_iff.mpr ht0
    calc L + 1 = k * t * δ := by
          simp only [t]; field_simp
      _ ≤ k * Real.sinh t * δ := by gcongr
  have := Real.add_one_le_exp (k * Real.sinh t * δ)
  linarith

/-- A unit vector orthogonal to any given vector of `ℝ³`. -/
theorem exists_unit_orthogonal (b : R3) : ∃ a : R3, ‖a‖ = 1 ∧ ⟪a, b⟫ = 0 := by
  have hrank : Module.finrank ℝ (ℝ ∙ b)ᗮ ≠ 0 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ b)
    have h2 : Module.finrank ℝ (ℝ ∙ b) ≤ 1 := by
      by_cases hb : b = 0
      · subst hb; rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; norm_num
      · rw [finrank_span_singleton hb]
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (ℝ ∙ b)ᗮ)
    (fun h => hrank (by rw [h]; exact finrank_bot ℝ R3))
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [real_inner_smul_left, real_inner_comm,
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hv, mul_zero]

theorem norm_cos_smul_add_sin_smul {a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (t : ℝ) : ‖Real.cos t • a + Real.sin t • b‖ = 1 := by
  have hsq : ‖Real.cos t • a + Real.sin t • b‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hab,
      ha, hb, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [Real.cos_sq_add_sin_sq t, sq_abs (Real.cos t), sq_abs (Real.sin t)]
  have h0 : 0 ≤ ‖Real.cos t • a + Real.sin t • b‖ := norm_nonneg _
  nlinarith [hsq]

/-- **Exterior range test on the full sphere.** If `z` is strictly separated from the bounded
measurable scatterer `X` by a hyperplane with unit normal `b`, then the point-source far field
`φ_z` is **not** the far field of any integrable volume density on `X`, i.e.
`φ_z ∉ Range (H*)` for the far-field (adjoint Herglotz) operator of `X`. -/
theorem pointSource_not_mem_farFieldRange {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hXR : X ⊆ closedBall (0 : R3) R) {b z : R3} (hb : ‖b‖ = 1)
    {M : ℝ} (hsep : ∀ y ∈ X, ⟪y, b⟫ ≤ M) (hz : M < ⟪z, b⟫) :
    ¬ ∃ f : R3 → ℂ, IntegrableOn f X ∧
      ∀ ω ∈ sphere (0 : R3) 1, densityFarField k X f ω = pointSourceFarField k z ω := by
  rintro ⟨f, hf, hω⟩
  obtain ⟨a, ha, hab⟩ := exists_unit_orthogonal b
  refine densityFarField_ne_pointSource_of_separated (a := a) hk hX hXR hf hsep hz one_pos
    fun t _ => ?_
  exact hω _ (mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul ha hb hab t))

end ExteriorRangeTest

/-! ### Section 3: the interior range test -/

section InteriorRangeTest

/-- Far field of the uniform density on the ball `closedBall 0 ε`. -/
def ballFarField (k ε : ℝ) (ω : R3) : ℂ :=
  ∫ v in closedBall (0 : R3) ε, planeWaveFun (-k) ω v

theorem planeWaveFun_add (k : ℝ) (θ x y : R3) :
    planeWaveFun k θ (x + y) = planeWaveFun k θ x * planeWaveFun k θ y := by
  unfold planeWaveFun
  rw [← Complex.exp_add, inner_add_left]
  push_cast
  ring_nf

/-- **Translation:** the far field of the uniform density `c` on `closedBall z ε ⊆ X` is
`c · φ_z(ω) · (far field of the centred ball)`. -/
theorem densityFarField_indicator_ball (k : ℝ) {X : Set R3} {z : R3} {ε : ℝ}
    (hball : closedBall z ε ⊆ X) (c : ℂ) (ω : R3) :
    densityFarField k X ((closedBall z ε).indicator fun _ => c) ω =
      c * pointSourceFarField k z ω * ballFarField k ε ω := by
  unfold densityFarField ballFarField pointSourceFarField
  have h1 : (fun y => planeWaveFun (-k) ω y * (closedBall z ε).indicator (fun _ => c) y) =
      (closedBall z ε).indicator fun y => planeWaveFun (-k) ω y * c := by
    funext y
    by_cases hy : y ∈ closedBall z ε
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  rw [h1, setIntegral_indicator measurableSet_closedBall, Set.inter_eq_right.mpr hball]
  have hmp := measurePreserving_add_left (volume : Measure R3) z
  have hemb : MeasurableEmbedding (fun v : R3 => z + v) :=
    (Homeomorph.addLeft z).measurableEmbedding
  rw [← hmp.setIntegral_preimage_emb hemb]
  have hpre : (fun v : R3 => z + v) ⁻¹' closedBall z ε = closedBall (0 : R3) ε := by
    ext v; simp [mem_closedBall, dist_eq_norm]
  rw [hpre]
  simp_rw [planeWaveFun_add]
  rw [← integral_const_mul]
  congr 1
  funext v
  ring

/-- **Rotation invariance:** the far field of a centred ball is the same in every direction of
the unit sphere (the reflection exchanging `ω` and `e` preserves the ball and the measure). -/
theorem ballFarField_eq_of_norm_eq_one (k ε : ℝ) {ω e : R3} (hω : ‖ω‖ = 1) (he : ‖e‖ = 1) :
    ballFarField k ε ω = ballFarField k ε e := by
  set Q : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (ω - e))ᗮ
  have hQω : Q ω = e := Submodule.reflection_sub (by rw [hω, he])
  have hQQ : ∀ v, Q (Q v) = v := fun v => Submodule.reflection_reflection _ v
  have hinner : ∀ v, ⟪Q v, ω⟫ = ⟪v, e⟫ := fun v => by
    rw [← hQω, ← LinearIsometryEquiv.inner_map_map Q (Q v) ω, hQQ]
  have hmp : MeasurePreserving Q := Q.measurePreserving
  have hemb : MeasurableEmbedding Q := Q.toHomeomorph.measurableEmbedding
  have hpre : (Q : R3 → R3) ⁻¹' closedBall (0 : R3) ε = closedBall 0 ε := by
    ext v; simp [mem_closedBall, dist_eq_norm]
  unfold ballFarField
  rw [← hmp.setIntegral_preimage_emb hemb, hpre]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [planeWaveFun, hinner]

/-- **Nonvanishing:** for `0 < ε` and `|k| ε < 1` the ball far field is nonzero (it is within
`|k| ε · vol` of `vol (closedBall 0 ε)`). -/
theorem ballFarField_ne_zero {k ε : ℝ} (hε : 0 < ε) (hkε : |k| * ε < 1) {e : R3} (he : ‖e‖ = 1) :
    ballFarField k ε e ≠ 0 := by
  set V : ℝ := (volume : Measure R3).real (closedBall (0 : R3) ε)
  have hV : 0 < V := by
    simp only [V, Measure.real, volume_closedBall_R3 0 hε.le]
    rw [ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hfin : (volume : Measure R3) (closedBall (0 : R3) ε) < ∞ := measure_closedBall_lt_top
  have hint : IntegrableOn (planeWaveFun (-k) e) (closedBall (0 : R3) ε) :=
    (continuous_planeWaveFun (-k) e).continuousOn.integrableOn_compact (isCompact_closedBall 0 ε)
  have hdiff : ‖ballFarField k ε e - (V : ℂ)‖ ≤ |k| * ε * V := by
    have hc : (V : ℂ) = ∫ _ in closedBall (0 : R3) ε, (1 : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, mul_one]
    unfold ballFarField
    rw [hc, ← integral_sub hint (integrableOn_const hfin.ne)]
    refine norm_setIntegral_le_of_norm_le_const hfin fun v hv => ?_
    have hv' : ‖v‖ ≤ ε := by simpa using hv
    have harg : planeWaveFun (-k) e v = Complex.exp (Complex.I * ((-k * ⟪v, e⟫ : ℝ) : ℂ)) := by
      unfold planeWaveFun; push_cast; ring_nf
    rw [harg]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    calc |k| * |⟪v, e⟫| ≤ |k| * (‖v‖ * ‖e‖) := by gcongr; exact abs_real_inner_le_norm v e
      _ ≤ |k| * ε := by rw [he, mul_one]; gcongr
  intro h0
  rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV] at hdiff
  nlinarith

/-- **Interior range test.** If a closed ball `closedBall z ε` (`ε > 0`) lies inside the scatterer
`X`, then the point-source far field `φ_z` **is** the far field of an explicit bounded volume
density on `X`: the constant `c ≠ 0` on a (possibly smaller) ball `closedBall z ε'`, `0 < ε' ≤ ε`.
Equivalently `φ_z ∈ Range (H*)`. -/
theorem pointSource_mem_farFieldRange (k : ℝ) {X : Set R3} {z : R3} {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall z ε ⊆ X) :
    ∃ ε' ∈ Ioc 0 ε, ∃ c : ℂ, c ≠ 0 ∧ ∀ ω ∈ sphere (0 : R3) 1,
      densityFarField k X ((closedBall z ε').indicator fun _ => c) ω =
        pointSourceFarField k z ω := by
  set ε' : ℝ := min ε (1 / (2 * (|k| + 1)))
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hkε : |k| * ε' < 1 := by
    have h1 : ε' ≤ 1 / (2 * (|k| + 1)) := min_le_right _ _
    calc |k| * ε' ≤ |k| * (1 / (2 * (|k| + 1))) := by gcongr
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith [abs_nonneg k]
  set e : R3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hne := ballFarField_ne_zero (k := k) hε' hkε he
  refine ⟨ε', ⟨hε', min_le_left _ _⟩, (ballFarField k ε' e)⁻¹, inv_ne_zero hne, ?_⟩
  intro ω hω
  have hω1 : ‖ω‖ = 1 := by simpa using hω
  rw [densityFarField_indicator_ball k ((closedBall_subset_closedBall (min_le_left _ _)).trans
    hball), ballFarField_eq_of_norm_eq_one k ε' hω1 he]
  field_simp

/-- **Convex scatterers: the range test separates interior from exterior exactly.** For a closed
convex bounded measurable scatterer `X`, the point-source far field `φ_z` is the far field of a
bounded density on `X` whenever `z ∈ interior X`, and of **no** integrable density on `X`
whenever `z ∉ X` (`k > 0`). Only boundary points `z ∈ frontier X` are not decided. -/
theorem convex_farFieldRange_test {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hXR : X ⊆ closedBall (0 : R3) R) (hconv : Convex ℝ X) (hclosed : IsClosed X)
    (z : R3) :
    (z ∈ interior X → ∃ ε > 0, ∃ c : ℂ, c ≠ 0 ∧ ∀ ω ∈ sphere (0 : R3) 1,
      densityFarField k X ((closedBall z ε).indicator fun _ => c) ω =
        pointSourceFarField k z ω) ∧
    (z ∉ X → ¬ ∃ f : R3 → ℂ, IntegrableOn f X ∧
      ∀ ω ∈ sphere (0 : R3) 1, densityFarField k X f ω = pointSourceFarField k z ω) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨r, hr, hrX⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨ε', hε', c, hc, h⟩ := pointSource_mem_farFieldRange k (half_pos hr)
      ((closedBall_subset_ball (half_lt_self hr)).trans hrX)
    exact ⟨ε', hε'.1, c, hc, h⟩
  · obtain ⟨φ, u, hφX, hφz⟩ := geometric_hahn_banach_closed_point hconv hclosed hz
    set b' : R3 := (InnerProductSpace.toDual ℝ R3).symm φ
    have hφ : ∀ y, φ y = ⟪y, b'⟫ := fun y => by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    by_cases hb' : b' = 0
    · -- `φ = 0` forces `X = ∅`; any unit normal then separates
      have hXe : ∀ y ∈ X, False := fun y hy => by
        have h1 := hφX y hy; have h2 := hφz
        rw [hφ, hb', inner_zero_right] at h1 h2; linarith
      set e : R3 := EuclideanSpace.single 0 1
      exact pointSource_not_mem_farFieldRange hk hX hXR (b := e) (by simp [e])
        (M := ⟪z, e⟫ - 1) (fun y hy => (hXe y hy).elim) (by linarith)
    · have hnb : 0 < ‖b'‖ := norm_pos_iff.mpr hb'
      refine pointSource_not_mem_farFieldRange hk hX hXR (b := ‖b'‖⁻¹ • b')
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnb.ne']) (M := u / ‖b'‖)
        (fun y hy => ?_) ?_
      · rw [real_inner_smul_right, ← hφ, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (hφX y hy).le hnb.le
      · rw [real_inner_smul_right, ← hφ, inv_mul_eq_div]
        exact div_lt_div_of_pos_right hφz hnb

end InteriorRangeTest

/-! ### Section 4: Herglotz operator, far-field operator and the factorization `F = H* T H` -/

section Factorization

/-- `L²` wavefields / contrast sources on the scatterer `X`. -/
abbrev L2X (X : Set R3) := Lp ℂ 2 ((volume : Measure R3).restrict X)

theorem isFiniteMeasure_restrict_of_subset_closedBall {X : Set R3} {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hXR).trans_lt measure_closedBall_lt_top⟩

variable (k : ℝ) (X : Set R3) [IsFiniteMeasure ((volume : Measure R3).restrict X)]

/-- The incident plane wave `y ↦ e^{i k ⟨y, θ⟩}` as an element of `L²(X)`. -/
def herglotzVec (θ : R3) : L2X X :=
  (MemLp.of_bound (continuous_planeWaveFun k θ).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_planeWaveFun k θ x).le)).toLp (planeWaveFun k θ)

theorem herglotzVec_coeFn (θ : R3) :
    (herglotzVec k X θ : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] planeWaveFun k θ :=
  MemLp.coeFn_toLp _

/-- `⟪u_θ, f⟫_{L²(X)}` is the far field of the density `f` in direction `θ`. -/
theorem inner_herglotzVec (θ : R3) (f : L2X X) :
    ⟪herglotzVec k X θ, f⟫_ℂ = densityFarField k X f θ := by
  rw [MeasureTheory.L2.inner_def]
  unfold densityFarField
  refine integral_congr_ae ?_
  filter_upwards [herglotzVec_coeFn k X θ] with y hy
  rw [hy, RCLike.inner_apply, planeWaveFun_neg_eq_conj, mul_comm]

theorem norm_herglotzVec_le (θ : R3) :
    ‖herglotzVec k X θ‖ ≤
      measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1 := by
  refine Lp.norm_le_of_ae_bound zero_le_one ?_
  filter_upwards [herglotzVec_coeFn k X θ] with y hy
  rw [hy, norm_planeWaveFun]

theorem norm_planeWaveFun_sub_le (θ θ' x : R3) :
    ‖planeWaveFun k θ x - planeWaveFun k θ' x‖ ≤ |k| * ‖x‖ * ‖θ - θ'‖ := by
  have h : planeWaveFun k θ x - planeWaveFun k θ' x = planeWaveFun k θ' x *
      (Complex.exp (Complex.I * ((k * ⟪x, θ - θ'⟫ : ℝ) : ℂ)) - 1) := by
    unfold planeWaveFun
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
    push_cast
    ring_nf
  rw [h, norm_mul, norm_planeWaveFun, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  gcongr
  exact abs_real_inner_le_norm _ _

/-- The plane-wave map `θ ↦ u_θ ∈ L²(X)` is continuous (Lipschitz) for a bounded scatterer. -/
theorem continuous_herglotzVec (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) : Continuous (herglotzVec k X) := by
  set C : ℝ := measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ *
    (|k| * |R|)
  have hC : 0 ≤ C := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun θ θ' => ?_).continuous
  rw [Real.coe_toNNReal _ hC, dist_eq_norm, dist_eq_norm]
  have h := Lp.norm_le_of_ae_bound (f := herglotzVec k X θ - herglotzVec k X θ')
    (C := |k| * |R| * ‖θ - θ'‖) (by positivity) (by
      filter_upwards [Lp.coeFn_sub (herglotzVec k X θ) (herglotzVec k X θ'),
        herglotzVec_coeFn k X θ, herglotzVec_coeFn k X θ', ae_restrict_mem hX]
        with x hx h1 h2 hxX
      rw [hx, Pi.sub_apply, h1, h2]
      refine (norm_planeWaveFun_sub_le k θ θ' x).trans ?_
      have hxR : ‖x‖ ≤ |R| := by
        have := hXR hxX
        rw [mem_closedBall, dist_zero_right] at this
        exact this.trans (le_abs_self R)
      gcongr)
  calc ‖herglotzVec k X θ - herglotzVec k X θ'‖
      ≤ measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ *
        (|k| * |R| * ‖θ - θ'‖) := h
    _ = C * ‖θ - θ'‖ := by simp only [C]; ring

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ] (dir : Ω → R3)

/-- Uniform bound `‖u_θ‖ ≤ B_X` for all plane waves. -/
abbrev herglotzBound : ℝ :=
  measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1

theorem memLp_farFieldFun (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (f : L2X X) :
    MemLp (fun ω => ⟪herglotzVec k X (dir ω), f⟫_ℂ) 2 μ :=
  MemLp.of_bound (((continuous_herglotzVec k X hX hXR).comp hdir).inner
    continuous_const).aestronglyMeasurable (herglotzBound X * ‖f‖)
    (Eventually.of_forall fun _ => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_herglotzVec_le k X _) (norm_nonneg _)))

/-- **The far-field operator of densities** `H* : L²(X) → L²(Ω, μ)`,
`(H* f)(ω) = ∫_X e^{-i k ⟨y, dir ω⟩} f(y) dy`, on a finite measure space of observation
directions (`Ω = S²` with surface measure, or `Ω = Fin N` with counting measure). -/
def farFieldAdj (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) : L2X X →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_farFieldFun k X μ dir hdir hX hXR f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => inner_add_right _ _ _)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => inner_smul_right _ _ _) }
    (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ * herglotzBound X)
    fun f => by
      change ‖(memLp_farFieldFun k X μ dir hdir hX hXR f).toLp _‖ ≤ _
      rw [mul_assoc]
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_farFieldFun k X μ dir hdir hX hXR f)] with ω hω
      rw [hω]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_herglotzVec_le k X _) (norm_nonneg _))

theorem farFieldAdj_coeFn (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (f : L2X X) :
    (farFieldAdj k X μ dir hdir hX hXR f : Ω → ℂ) =ᵐ[μ]
      fun ω => densityFarField k X f (dir ω) := by
  change ((memLp_farFieldFun k X μ dir hdir hX hXR f).toLp _ : Ω → ℂ) =ᵐ[μ] _
  filter_upwards [MemLp.coeFn_toLp (memLp_farFieldFun k X μ dir hdir hX hXR f)] with ω hω
  rw [hω, inner_herglotzVec]

/-- **The Herglotz operator** `H = (H*)† : L²(Ω, μ) → L²(X)`. -/
def herglotzOp (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) : Lp ℂ 2 μ →L[ℂ] L2X X :=
  ContinuousLinearMap.adjoint (farFieldAdj k X μ dir hdir hX hXR)

theorem integrable_smul_herglotzVec [SecondCountableTopology Ω] (hdir : Continuous dir)
    (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (g : Lp ℂ 2 μ) :
    Integrable (fun θ => g θ • herglotzVec k X (dir θ)) μ := by
  have hg : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable one_le_two
  refine Integrable.mono' (hg.norm.mul_const (herglotzBound X))
    ((Lp.aestronglyMeasurable g).smul
      ((continuous_herglotzVec k X hX hXR).comp hdir).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun θ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_herglotzVec_le k X _) (norm_nonneg _)

/-- **The Herglotz operator is the superposition of plane waves:**
`H g = ∫_Ω g(θ) u_{dir θ} dμ(θ)` (Bochner integral in `L²(X)`). -/
theorem herglotzOp_eq_integral [SecondCountableTopology Ω] (hdir : Continuous dir)
    (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (g : Lp ℂ 2 μ) :
    herglotzOp k X μ dir hdir hX hXR g = ∫ θ, g θ • herglotzVec k X (dir θ) ∂μ := by
  refine ext_inner_left ℂ fun f => ?_
  rw [herglotzOp, ContinuousLinearMap.adjoint_inner_right,
    ← integral_inner (integrable_smul_herglotzVec k X μ dir hdir hX hXR g),
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [farFieldAdj_coeFn k X μ dir hdir hX hXR f] with θ hθ
  rw [hθ, inner_smul_right, ← inner_conj_symm f (herglotzVec k X (dir θ)), inner_herglotzVec,
    RCLike.inner_apply, mul_comm]

/-- The far-field kernel `A_T(ω, θ) = ⟪u_ω, T u_θ⟫_{L²(X)}` of a contrast operator `T`. -/
def farFieldKernel (T : L2X X →L[ℂ] L2X X) (ω θ : R3) : ℂ :=
  ⟪herglotzVec k X ω, T (herglotzVec k X θ)⟫_ℂ

/-- **Factorization of the far-field operator** `F = H* T H`: for every contrast operator `T` on
`L²(X)` and every density of incident directions `g ∈ L²(Ω, μ)`,
`(H* T H g)(ω) = ∫_Ω A_T(dir ω, dir θ) g(θ) dμ(θ)` for `μ`-a.e. `ω`. -/
theorem farFieldOp_factorization [SecondCountableTopology Ω] (hdir : Continuous dir)
    (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (T : L2X X →L[ℂ] L2X X) (g : Lp ℂ 2 μ) :
    (farFieldAdj k X μ dir hdir hX hXR (T (herglotzOp k X μ dir hdir hX hXR g)) : Ω → ℂ)
      =ᵐ[μ] fun ω => ∫ θ, farFieldKernel k X T (dir ω) (dir θ) * g θ ∂μ := by
  filter_upwards [farFieldAdj_coeFn k X μ dir hdir hX hXR
    (T (herglotzOp k X μ dir hdir hX hXR g))] with ω hω
  have hint := integrable_smul_herglotzVec k X μ dir hdir hX hXR g
  rw [hω, ← inner_herglotzVec, herglotzOp_eq_integral, ← T.integral_comp_comm hint,
    ← integral_inner (T.integrable_comp hint)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [map_smul, inner_smul_right, farFieldKernel]
  ring

/-- **The `N`-angle far-field matrix.** With `N` incident/observation directions `θ : Fin N → ℝ³`
and counting measure, the factorized operator `H* T H` acts as the `N × N` far-field matrix
`F_ij = A_T(θ_i, θ_j)`: `(H* T H g)_i = ∑_j F_ij g_j` for every `i`. -/
theorem farFieldMatrix_factorization {N : ℕ} (θ : Fin N → R3) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (T : L2X X →L[ℂ] L2X X)
    (g : Lp ℂ 2 (Measure.count : Measure (Fin N))) (i : Fin N) :
    (farFieldAdj k X Measure.count θ continuous_of_discreteTopology hX hXR
      (T (herglotzOp k X Measure.count θ continuous_of_discreteTopology hX hXR g)) : Fin N → ℂ) i
      = ∑ j, farFieldKernel k X T (θ i) (θ j) * g j := by
  have h := farFieldOp_factorization k X Measure.count θ continuous_of_discreteTopology hX hXR T g
  have hi := Measure.ae_count_iff.mp h i
  simp only at hi
  rw [hi, integral_count]

end Factorization

/-! ### Section 5: the contrast operator, Born and Lippmann–Schwinger middle factors -/

section ContrastOperator

variable (k : ℝ) (X : Set R3)

/-- **Multiplication by the volume contrast** `M_η : L²(X) → L²(X)`, `f ↦ η f`, for
`η ∈ L^∞(X)`. -/
def contrastOp (η : LInfR3 X) : L2X X →L[ℂ] L2X X :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL ((volume : Measure R3).restrict X) ∞ 2 2 η

theorem contrastOp_coeFn (η : LInfR3 X) (f : L2X X) :
    (contrastOp X η f : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun y => η y * f y :=
  ContinuousLinearMap.coeFn_holder _ _ _

/-- `⟪f, M_η f⟫ = ∫_X η |f|²`. -/
theorem inner_contrastOp (η : LInfR3 X) (f : L2X X) :
    ⟪f, contrastOp X η f⟫_ℂ =
      ∫ y, η y * ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂(volume : Measure R3).restrict X := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [contrastOp_coeFn X η f] with y hy
  rw [hy, RCLike.inner_apply]
  push_cast
  rw [← Complex.mul_conj']
  ring

theorem integrable_inner_contrastOp (η : LInfR3 X) (f : L2X X) :
    Integrable (fun y => η y * ((‖f y‖ ^ 2 : ℝ) : ℂ)) ((volume : Measure R3).restrict X) := by
  refine (MeasureTheory.L2.integrable_inner f (contrastOp X η f)).congr ?_
  filter_upwards [contrastOp_coeFn X η f] with y hy
  rw [hy, RCLike.inner_apply]
  push_cast
  rw [← Complex.mul_conj']
  ring

/-- **Absorbing contrast** (`Im η ≥ 0`): `Im ⟪f, M_η f⟫ ≥ 0`. -/
theorem im_inner_contrastOp_nonneg (η : LInfR3 X)
    (hη : ∀ᵐ y ∂(volume : Measure R3).restrict X, 0 ≤ (η y).im) (f : L2X X) :
    0 ≤ (⟪f, contrastOp X η f⟫_ℂ).im := by
  rw [inner_contrastOp, ← RCLike.im_to_complex, ← integral_im (integrable_inner_contrastOp X η f)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hη] with y hy
  simp only [RCLike.im_to_complex, Complex.im_mul_ofReal, Pi.zero_apply]
  positivity

/-- **Nonnegative contrast** (`Re η ≥ 0`): `Re ⟪f, M_η f⟫ ≥ 0`. -/
theorem re_inner_contrastOp_nonneg (η : LInfR3 X)
    (hη : ∀ᵐ y ∂(volume : Measure R3).restrict X, 0 ≤ (η y).re) (f : L2X X) :
    0 ≤ (⟪f, contrastOp X η f⟫_ℂ).re := by
  rw [inner_contrastOp, ← RCLike.re_to_complex, ← integral_re (integrable_inner_contrastOp X η f)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hη] with y hy
  simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Pi.zero_apply]
  positivity

/-- **Signed (real) contrast** (`Im η = 0`): `M_η` is self-adjoint (in particular normal). -/
theorem isSelfAdjoint_contrastOp (η : LInfR3 X)
    (hη : ∀ᵐ y ∂(volume : Measure R3).restrict X, (η y).im = 0) :
    IsSelfAdjoint (contrastOp X η) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g => ?_
  change ⟪contrastOp X η f, g⟫_ℂ = ⟪f, contrastOp X η g⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [contrastOp_coeFn X η f, contrastOp_coeFn X η g, hη] with y hf hg hy
  have hconj : (starRingEnd ℂ) (η y) = η y := Complex.conj_eq_iff_im.mpr hy
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, hconj]
  ring

/-- **Born middle factor** `T_B = (k² / 4π) M_η`. -/
def bornContrastOp (η : LInfR3 X) : L2X X →L[ℂ] L2X X :=
  (((k ^ 2 / (4 * Real.pi) : ℝ)) : ℂ) • contrastOp X η

/-- **The Born far-field kernel is the first-order far-field pattern:**
`A_{T_B}(ω, θ) = (k² / 4π) ∫_X e^{-i k ⟨y, ω⟩} η(y) e^{i k ⟨y, θ⟩} dy`. -/
theorem farFieldKernel_born [IsFiniteMeasure ((volume : Measure R3).restrict X)]
    (η : LInfR3 X) (ω θ : R3) :
    farFieldKernel k X (bornContrastOp k X η) ω θ =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ y in X, planeWaveFun (-k) ω y * (η y * planeWaveFun k θ y) := by
  unfold farFieldKernel bornContrastOp
  rw [smul_apply, inner_smul_right, inner_herglotzVec]
  congr 1
  unfold densityFarField
  refine integral_congr_ae ?_
  filter_upwards [contrastOp_coeFn X η (herglotzVec k X θ), herglotzVec_coeFn k X θ] with y h1 h2
  rw [h1, h2]

/-- **Lippmann–Schwinger middle factor** `T_η = M_η (I - K M_η)⁻¹`, for any bounded volume
potential `K` on `L²(X)` in the Neumann regime `‖K M_η‖ < 1`. -/
def lsContrastOp (K : L2X X →L[ℂ] L2X X) (η : LInfR3 X) (h : ‖K ∘L contrastOp X η‖ < 1) :
    L2X X →L[ℂ] L2X X :=
  contrastOp X η ∘L ↑(Units.oneSub (K ∘L contrastOp X η) h)⁻¹

/-- **Factorization through the Lippmann–Schwinger total field.** With
`u_θ = (I - K M_η)⁻¹ u_θ^inc`, the total field solves `u_θ = u_θ^inc + K (η u_θ)` and the far-field
kernel of `T_η` is the nonlinear far field `A(ω, θ) = ∫_X e^{-i k ⟨y, ω⟩} η(y) u_θ(y) dy`. -/
theorem lsContrastOp_factorization [IsFiniteMeasure ((volume : Measure R3).restrict X)]
    (K : L2X X →L[ℂ] L2X X) (η : LInfR3 X)
    (h : ‖K ∘L contrastOp X η‖ < 1) (ω θ : R3) :
    let u := (↑(Units.oneSub (K ∘L contrastOp X η) h)⁻¹ : L2X X →L[ℂ] L2X X)
      (herglotzVec k X θ)
    u = herglotzVec k X θ + K (contrastOp X η u) ∧
      farFieldKernel k X (lsContrastOp X K η h) ω θ =
        densityFarField k X (contrastOp X η u) ω := by
  intro u
  refine ⟨?_, ?_⟩
  · have h1 : (1 - K ∘L contrastOp X η) u = herglotzVec k X θ := by
      have := congrArg (fun A : L2X X →L[ℂ] L2X X => A (herglotzVec k X θ))
        (Units.oneSub (K ∘L contrastOp X η) h).mul_inv
      simp only [Units.val_oneSub] at this
      rw [mul_apply_eq_comp, one_apply_eq_self] at this
      exact this
    rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply] at h1
    rw [← h1]; abel
  · exact inner_herglotzVec k X ω _

end ContrastOperator

/-! ### Section 6: sign structure of the far-field operator -/

section FarFieldSign

variable (k : ℝ) (X : Set R3) [IsFiniteMeasure ((volume : Measure R3).restrict X)]
  {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ] (dir : Ω → R3)

/-- `⟪g, H* T H g⟫ = ⟪H g, T H g⟫`. -/
theorem inner_farFieldOp (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (T : L2X X →L[ℂ] L2X X) (g : Lp ℂ 2 μ) :
    ⟪g, farFieldAdj k X μ dir hdir hX hXR (T (herglotzOp k X μ dir hdir hX hXR g))⟫_ℂ =
      ⟪herglotzOp k X μ dir hdir hX hXR g, T (herglotzOp k X μ dir hdir hX hXR g)⟫_ℂ := by
  rw [herglotzOp, ContinuousLinearMap.adjoint_inner_left]

/-- **Absorbing contrast ⇒ `Im ⟪g, F g⟫ ≥ 0`** for the far-field operator `F = H* T H`. -/
theorem im_inner_farFieldOp_nonneg (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (T : L2X X →L[ℂ] L2X X)
    (hT : ∀ f, 0 ≤ (⟪f, T f⟫_ℂ).im) (g : Lp ℂ 2 μ) :
    0 ≤ (⟪g, farFieldAdj k X μ dir hdir hX hXR (T (herglotzOp k X μ dir hdir hX hXR g))⟫_ℂ).im :=
  by rw [inner_farFieldOp]; exact hT _

/-- **Nonnegative contrast ⇒ `Re ⟪g, F g⟫ ≥ 0`.** -/
theorem re_inner_farFieldOp_nonneg (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (T : L2X X →L[ℂ] L2X X)
    (hT : ∀ f, 0 ≤ (⟪f, T f⟫_ℂ).re) (g : Lp ℂ 2 μ) :
    0 ≤ (⟪g, farFieldAdj k X μ dir hdir hX hXR (T (herglotzOp k X μ dir hdir hX hXR g))⟫_ℂ).re :=
  by rw [inner_farFieldOp]; exact hT _

/-- **Self-adjoint middle factor ⇒ self-adjoint (hence normal) far-field operator.** -/
theorem isSelfAdjoint_farFieldOp (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) {T : L2X X →L[ℂ] L2X X} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (farFieldAdj k X μ dir hdir hX hXR ∘L T ∘L herglotzOp k X μ dir hdir hX hXR) :=
  hT.conj_adjoint _

/-- **Born far-field operator for a signed / absorbing / nonnegative contrast.** For the Born
middle factor `T_B = (k² / 4π) M_η`: if `Im η ≥ 0` then `Im ⟪g, F g⟫ ≥ 0`; if `η` is real then `F`
is self-adjoint; if `η` is real and nonnegative then additionally `⟪g, F g⟫ ≥ 0` in real part. -/
theorem born_farFieldOp_sign (hdir : Continuous dir) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    ((∀ᵐ y ∂(volume : Measure R3).restrict X, 0 ≤ (η y).im) → ∀ g : Lp ℂ 2 μ,
      0 ≤ (⟪g, farFieldAdj k X μ dir hdir hX hXR
        (bornContrastOp k X η (herglotzOp k X μ dir hdir hX hXR g))⟫_ℂ).im) ∧
    ((∀ᵐ y ∂(volume : Measure R3).restrict X, (η y).im = 0) →
      IsSelfAdjoint (farFieldAdj k X μ dir hdir hX hXR ∘L bornContrastOp k X η ∘L
        herglotzOp k X μ dir hdir hX hXR)) ∧
    ((∀ᵐ y ∂(volume : Measure R3).restrict X, 0 ≤ (η y).re) → ∀ g : Lp ℂ 2 μ,
      0 ≤ (⟪g, farFieldAdj k X μ dir hdir hX hXR
        (bornContrastOp k X η (herglotzOp k X μ dir hdir hX hXR g))⟫_ℂ).re) := by
  have hc : 0 ≤ k ^ 2 / (4 * Real.pi) := by positivity
  refine ⟨fun hη g => ?_, fun hη => ?_, fun hη g => ?_⟩
  · refine im_inner_farFieldOp_nonneg k X μ dir hdir hX hXR _ (fun f => ?_) g
    rw [bornContrastOp, smul_apply, inner_smul_right, Complex.im_ofReal_mul]
    exact mul_nonneg hc (im_inner_contrastOp_nonneg X η hη f)
  · refine isSelfAdjoint_farFieldOp k X μ dir hdir hX hXR ?_
    rw [bornContrastOp]
    have hr : IsSelfAdjoint (((k ^ 2 / (4 * Real.pi) : ℝ)) : ℂ) := Complex.conj_ofReal _
    exact hr.smul (isSelfAdjoint_contrastOp X η hη)
  · refine re_inner_farFieldOp_nonneg k X μ dir hdir hX hXR _ (fun f => ?_) g
    rw [bornContrastOp, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
    exact mul_nonneg hc (re_inner_contrastOp_nonneg X η hη f)

end FarFieldSign

/-! ### Section 7: linear sampling on `L²(S²)` and an explicit witness -/

section LinearSamplingSphere

/-- The unit sphere of observation / incidence directions. -/
abbrev S2 := sphere (0 : R3) 1

/-- Surface measure on `S²` (the cone measure of Lebesgue measure). -/
abbrev sphereMeasure : Measure S2 := (volume : Measure R3).toSphere

theorem continuous_pointSourceFarField (k : ℝ) (z : R3) :
    Continuous (fun ω : R3 => pointSourceFarField k z ω) := by
  unfold pointSourceFarField planeWaveFun
  fun_prop

/-- The linear-sampling right-hand side `φ_z ∈ L²(S²)`, `φ_z(ω) = e^{-i k ⟨z, ω⟩}`. -/
def pointSourceLp (k : ℝ) (z : R3) : Lp ℂ 2 sphereMeasure :=
  (MemLp.of_bound ((continuous_pointSourceFarField k z).comp
    continuous_subtype_val).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => (norm_planeWaveFun (-k) ω.1 z).le)).toLp
    fun ω => pointSourceFarField k z ω.1

theorem pointSourceLp_coeFn (k : ℝ) (z : R3) :
    (pointSourceLp k z : S2 → ℂ) =ᵐ[sphereMeasure] fun ω => pointSourceFarField k z ω.1 :=
  MemLp.coeFn_toLp _

variable (k : ℝ) (X : Set R3) [IsFiniteMeasure ((volume : Measure R3).restrict X)]

/-- **Linear sampling, exterior points.** If `z` is strictly separated from the bounded measurable
scatterer `X` by a hyperplane (unit normal `b`), then `φ_z ∉ Range (H*)` in `L²(S²)`; in
particular the far-field equation `F g = H* T H g = φ_z` has **no solution** `g ∈ L²(S²)` for
**any** middle factor `T` (Born, Lippmann–Schwinger, or otherwise). -/
theorem linearSampling_exterior {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) {b z : R3} (hb : ‖b‖ = 1) {M : ℝ}
    (hsep : ∀ y ∈ X, ⟪y, b⟫ ≤ M) (hz : M < ⟪z, b⟫) :
    (∀ f : L2X X, farFieldAdj k X sphereMeasure Subtype.val continuous_subtype_val hX hXR f ≠
      pointSourceLp k z) ∧
    ∀ (T : L2X X →L[ℂ] L2X X) (g : Lp ℂ 2 sphereMeasure),
      farFieldAdj k X sphereMeasure Subtype.val continuous_subtype_val hX hXR
        (T (herglotzOp k X sphereMeasure Subtype.val continuous_subtype_val hX hXR g)) ≠
        pointSourceLp k z := by
  have hmain : ∀ f : L2X X,
      farFieldAdj k X sphereMeasure Subtype.val continuous_subtype_val hX hXR f ≠
        pointSourceLp k z := by
    intro f heq
    have hae : (fun ω : S2 => densityFarField k X f ω.1) =ᵐ[sphereMeasure]
        fun ω => pointSourceFarField k z ω.1 := by
      filter_upwards [farFieldAdj_coeFn k X sphereMeasure Subtype.val continuous_subtype_val
        hX hXR f, pointSourceLp_coeFn k z] with ω h1 h2
      rw [← h1, ← h2, heq]
    have hcont : Continuous (fun ω : S2 => densityFarField k X f ω.1) := by
      have : (fun ω : S2 => densityFarField k X f ω.1) =
          fun ω => ⟪herglotzVec k X ω.1, f⟫_ℂ := funext fun ω => (inner_herglotzVec k X _ f).symm
      rw [this]
      exact ((continuous_herglotzVec k X hX hXR).comp continuous_subtype_val).inner
        continuous_const
    have heq' := (hcont.ae_eq_iff_eq sphereMeasure
      ((continuous_pointSourceFarField k z).comp continuous_subtype_val)).mp hae
    refine pointSource_not_mem_farFieldRange hk hX hXR hb hsep hz
      ⟨f, (Lp.memLp f).integrable one_le_two, fun ω hω => ?_⟩
    exact congrFun heq' ⟨ω, hω⟩
  exact ⟨hmain, fun T g => hmain _⟩

/-- **Linear sampling, interior points.** If `closedBall z ε ⊆ X` (`ε > 0`), then for every
invertible middle factor `T` there is a contrast source `f ∈ L²(X)` with `H* (T f) = φ_z`
exactly in `L²(S²)`: `φ_z ∈ Range (H* T) = Range (H*)`. -/
theorem linearSampling_interior (hX : MeasurableSet X) {R : ℝ}
    (hXR : X ⊆ closedBall (0 : R3) R) {z : R3} {ε : ℝ} (hε : 0 < ε) (hball : closedBall z ε ⊆ X)
    (T : L2X X ≃L[ℂ] L2X X) :
    ∃ f : L2X X, farFieldAdj k X sphereMeasure Subtype.val continuous_subtype_val hX hXR (T f) =
      pointSourceLp k z := by
  obtain ⟨ε', -, c, -, h⟩ := pointSource_mem_farFieldRange k hε hball
  set ind : R3 → ℂ := (closedBall z ε').indicator fun _ => c
  have hind : MemLp ind 2 ((volume : Measure R3).restrict X) :=
    MemLp.of_bound ((measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable)
      ‖c‖ (Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
  refine ⟨T.symm (hind.toLp ind), ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Lp.ext ?_
  filter_upwards [farFieldAdj_coeFn k X sphereMeasure Subtype.val continuous_subtype_val hX hXR
    (hind.toLp ind), pointSourceLp_coeFn k z] with ω h1 h2
  rw [h1, h2, ← h ω.1 ω.2]
  unfold densityFarField
  refine integral_congr_ae ?_
  filter_upwards [hind.coeFn_toLp] with y hy
  rw [hy]

instance isFiniteMeasure_restrict_unitBall :
    IsFiniteMeasure ((volume : Measure R3).restrict (closedBall (0 : R3) 1)) :=
  isFiniteMeasure_restrict_of_subset_closedBall subset_rfl

/-- The unit contrast `η ≡ 1` on the unit ball. -/
def unitContrast : LInfR3 (closedBall (0 : R3) 1) :=
  (memLp_top_const (1 : ℂ)).toLp _

/-- **Witness (unit ball, `k = 1`, `η ≡ 1`).** The range test succeeds at the centre `z = 0`
(`φ_0 ∈ Range (H*)`), fails at the exterior point `z = 2 e₀` for every far-field equation
`F g = φ_z`, and the Born far-field operator `F = H* T_B H` of the real nonnegative contrast is
self-adjoint with `Re ⟪g, F g⟫ ≥ 0`. -/
theorem linearSampling_unitBall_witness :
    (∃ f : L2X (closedBall (0 : R3) 1), farFieldAdj 1 (closedBall (0 : R3) 1) sphereMeasure
      Subtype.val continuous_subtype_val measurableSet_closedBall subset_rfl f =
        pointSourceLp 1 0) ∧
    (∀ (T : L2X (closedBall (0 : R3) 1) →L[ℂ] L2X (closedBall (0 : R3) 1))
      (g : Lp ℂ 2 sphereMeasure),
      farFieldAdj 1 (closedBall (0 : R3) 1) sphereMeasure Subtype.val continuous_subtype_val
        measurableSet_closedBall subset_rfl (T (herglotzOp 1 (closedBall (0 : R3) 1)
          sphereMeasure Subtype.val continuous_subtype_val measurableSet_closedBall subset_rfl g))
        ≠ pointSourceLp 1 ((2 : ℝ) • EuclideanSpace.single 0 1)) ∧
    IsSelfAdjoint (farFieldAdj 1 (closedBall (0 : R3) 1) sphereMeasure Subtype.val
      continuous_subtype_val measurableSet_closedBall subset_rfl ∘L
      bornContrastOp 1 (closedBall (0 : R3) 1) unitContrast ∘L
      herglotzOp 1 (closedBall (0 : R3) 1) sphereMeasure Subtype.val continuous_subtype_val
        measurableSet_closedBall subset_rfl) ∧
    ∀ g : Lp ℂ 2 sphereMeasure, 0 ≤ (⟪g, farFieldAdj 1 (closedBall (0 : R3) 1) sphereMeasure
      Subtype.val continuous_subtype_val measurableSet_closedBall subset_rfl
        (bornContrastOp 1 (closedBall (0 : R3) 1) unitContrast (herglotzOp 1
          (closedBall (0 : R3) 1) sphereMeasure Subtype.val continuous_subtype_val
            measurableSet_closedBall subset_rfl g))⟫_ℂ).re := by
  set e : R3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hη : (unitContrast : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict (closedBall (0 : R3) 1)]
      fun _ => (1 : ℂ) := MemLp.coeFn_toLp _
  have hsign := born_farFieldOp_sign 1 (closedBall (0 : R3) 1) sphereMeasure Subtype.val
    continuous_subtype_val measurableSet_closedBall subset_rfl unitContrast
  refine ⟨?_, ?_, hsign.2.1 ?_, hsign.2.2 ?_⟩
  · obtain ⟨f, hf⟩ := linearSampling_interior 1 (closedBall (0 : R3) 1)
      measurableSet_closedBall subset_rfl one_pos subset_rfl (ContinuousLinearEquiv.refl ℂ _)
    exact ⟨f, hf⟩
  · refine (linearSampling_exterior (closedBall (0 : R3) 1) one_pos measurableSet_closedBall
      subset_rfl he (M := 1) (fun y hy => ?_) ?_).2
    · have hy' : ‖y‖ ≤ 1 := by simpa using hy
      calc ⟪y, e⟫ ≤ ‖y‖ * ‖e‖ := real_inner_le_norm y e
        _ ≤ 1 := by rw [he, mul_one]; exact hy'
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; norm_num
  · filter_upwards [hη] with y hy; simp [hy]
  · filter_upwards [hη] with y hy; simp [hy]

end LinearSamplingSphere

end MathlibExt.Analysis.Scattering.InverseObstacleLinearSampling3D
