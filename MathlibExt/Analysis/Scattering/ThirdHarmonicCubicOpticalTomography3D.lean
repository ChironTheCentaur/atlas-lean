/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Third-Harmonic Generation (THG) Cubic Optical Tomography in `ℝ³`

Track U, rung U1. A fundamental field `u` of frequency `k` in a medium with a cubic
susceptibility `χ` supported in a bounded scatterer `X ⊆ ℝ³` radiates a third-harmonic field
`v` of frequency `3k` solving
`Δ v + (3k)² v = -(3k)² χ u³`
(we write the source as `(3k)² χ u³`, so the brief's `χ⁽³⁾` is `(3k)² χ`; undepleted pump: the
harmonic does not feed back into `u`). The structure mirrors the quadratic SHG rung (Track N,
rung N2, atlas-lean PR #632, not on `main`); nothing here is imported from it. We prove:

1. **THG field and data.** `thgField k χ u` is the outgoing volume potential of `χ u³` at
   frequency `3k`; it solves the whole-space distributional THG equation
   (`thgField_distributional`), the classical homogeneous Helmholtz equation outside the scatterer
   (`thgField_exterior`), and its far-field limit is `((3k)² / (4π)) · thgData k X χ u ω`
   (`tendsto_thgField_farField`), where
   `thgData k X χ u ω = ∫_X e^{-3ik⟨x,ω⟩} χ(x) u(x)³ dx`.
2. **Exact three-wave cubic structure.** `thgData` is the diagonal of the symmetric trilinear
   form `T(a,b,c) = ∫_X e^{-3ik⟨x,ω⟩} χ a b c` (`thgData_eq_thgMixed`, `thgMixed_comm₁₂`,
   `thgMixed_comm₂₃`); for a superposed field `ε₁ a + ε₂ b + ε₃ c` the data is *exactly* the
   ten-term cubic polynomial in `ε` (`thgData_three_wave`); the mixed third derivative
   `∂³/∂ε₁∂ε₂∂ε₃` at `0` is `6 T(a,b,c)` (`thgData_mixed_deriv`); and **multi-amplitude
   polarization** with the four sign patterns
   `T(a,b,c) = (D(a+b+c) - D(a+b-c) - D(a-b+c) + D(a-b-c)) / 24`
   isolates the trilinear term exactly (`thgMixed_eq_polarization`).
3. **Triple-sum-frequency Fourier data.** For incident plane waves of directions `d₁, d₂, d₃`
   the trilinear term is `𝓕(1_X χ)` at the transfer `(k / 2π)(3ω - d₁ - d₂ - d₃)`
   (`thgMixed_planeWave_eq_fourier`); these transfers over unit `ω, dᵢ` fill exactly the closed
   ball of radius `3k/π` (`triFreqCoverage_eq_closedBall`), and the single-direction **Ewald
   slice** `{(k/2π)(3ω - 3d) : ‖ω‖ = 1}` is exactly the sphere of radius `3k/2π` centred at
   `-(3k/2π) d` (`thgEwaldSlice_eq_sphere`). With a linear background
   (`u = plane wave + s`, `‖s‖ ≤ σ` on `X`) the trilinear term equals the Fourier datum up to
   the explicit floor `((1+σ₁)(1+σ₂)(1+σ₃) - 1) ‖χ‖_{L¹(X)}`
   (`norm_thgMixed_totalField_sub_fourier_le`).
4. **Stability.** Forward Lipschitz bound in `χ` (`norm_thgMixed_sub_le`); Lipschitz
   stability of the Fourier data map with constant `1/24` per polarization datum
   (`norm_fourier_sub_le_polarization`); noisy reconstruction error `δ / 6`
   (`norm_thgEstimator_sub_fourier_le`, with background floor in
   `norm_thgEstimator_totalField_sub_fourier_le`).
5. **Uniqueness.** Multi-frequency plane-wave THG data determine `𝓕(1_X χ)` everywhere
   (`fourier_indicator_eq_of_thgData_eq`) and hence `χ ∈ L²_X` itself
   (`eq_of_thgData_eq`).

Not attacked: single-frequency uniqueness (needs analytic continuation of `𝓕(1_X χ)` off the
ball of radius `3k/π`), stability of `χ` itself in a norm (only the Fourier data map is
Lipschitz), pump depletion / back-coupling of `v` into `u`, self- and cross-phase modulation of
the fundamental by `χ⁽³⁾` (the Kerr rung H3, PR #589, treats that), and existence of the total
fundamental field (taken as an input).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology Laplacian
open scoped RealInnerProductSpace SchwartzMap ENNReal

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: THG data and the exact three-wave cubic structure -/

section ThreeWave

/-- **THG far-field data** `D_k[χ, u](ω) = ∫_X e^{-3ik⟨x,ω⟩} χ(x) u(x)³ dx`. -/
def thgData (k : ℝ) (X : Set R3) (χ u : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ x in X, planeWaveFun (-(3 * k)) ω x * (χ x * u x ^ 3)

/-- **Three-wave interaction form**
`T_k[χ](a, b, c)(ω) = ∫_X e^{-3ik⟨x,ω⟩} χ(x) a(x) b(x) c(x) dx`. -/
def thgMixed (k : ℝ) (X : Set R3) (χ a b c : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ x in X, planeWaveFun (-(3 * k)) ω x * (χ x * (a x * b x * c x))

/-- A field `a` is a.e.-bounded by `M` and measurable on `X`. -/
def BoundedOn (X : Set R3) (a : R3 → ℂ) (M : ℝ) : Prop :=
  AEStronglyMeasurable a ((volume : Measure R3).restrict X) ∧
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖a x‖ ≤ M

theorem boundedOn_planeWave (X : Set R3) (k : ℝ) (d : R3) :
    BoundedOn X (planeWaveFun k d) 1 :=
  ⟨(continuous_planeWaveFun k d).aestronglyMeasurable,
    Eventually.of_forall fun x => (norm_planeWaveFun k d x).le⟩

theorem BoundedOn.add {X : Set R3} {a b : R3 → ℂ} {Ma Mb : ℝ} (ha : BoundedOn X a Ma)
    (hb : BoundedOn X b Mb) : BoundedOn X (fun x => a x + b x) (Ma + Mb) := by
  refine ⟨ha.1.add hb.1, ?_⟩
  filter_upwards [ha.2, hb.2] with x hax hbx
  exact (norm_add_le _ _).trans (add_le_add hax hbx)

theorem BoundedOn.sub {X : Set R3} {a b : R3 → ℂ} {Ma Mb : ℝ} (ha : BoundedOn X a Ma)
    (hb : BoundedOn X b Mb) : BoundedOn X (fun x => a x - b x) (Ma + Mb) := by
  refine ⟨ha.1.sub hb.1, ?_⟩
  filter_upwards [ha.2, hb.2] with x hax hbx
  exact (norm_sub_le _ _).trans (add_le_add hax hbx)

theorem integrable_thgMixed_integrand (k : ℝ) {X : Set R3} {χ a b c : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb Mc : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb)
    (hc : BoundedOn X c Mc) :
    Integrable (fun x => planeWaveFun (-(3 * k)) ω x * (χ x * (a x * b x * c x)))
      ((volume : Measure R3).restrict X) := by
  have hf : AEStronglyMeasurable (fun x => planeWaveFun (-(3 * k)) ω x * (a x * b x * c x))
      ((volume : Measure R3).restrict X) :=
    (continuous_planeWaveFun _ ω).aestronglyMeasurable.mul ((ha.1.mul hb.1).mul hc.1)
  have hbd : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖planeWaveFun (-(3 * k)) ω x * (a x * b x * c x)‖ ≤ Ma * Mb * Mc := by
    filter_upwards [ha.2, hb.2, hc.2] with x hax hbx hcx
    rw [norm_mul, norm_planeWaveFun, one_mul, norm_mul, norm_mul]
    have hMa : 0 ≤ Ma := (norm_nonneg _).trans hax
    have hMb : 0 ≤ Mb := (norm_nonneg _).trans hbx
    exact mul_le_mul (mul_le_mul hax hbx (norm_nonneg _) hMa) hcx (norm_nonneg _)
      (mul_nonneg hMa hMb)
  refine (Integrable.bdd_mul hχ hf hbd).congr (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- `thgData` is the diagonal of the trilinear form. -/
theorem thgData_eq_thgMixed (k : ℝ) (X : Set R3) (χ u : R3 → ℂ) (ω : R3) :
    thgData k X χ u ω = thgMixed k X χ u u u ω := by
  unfold thgData thgMixed
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  ring

/-- Symmetry of the trilinear form in its first two slots. -/
theorem thgMixed_comm₁₂ (k : ℝ) (X : Set R3) (χ a b c : R3 → ℂ) (ω : R3) :
    thgMixed k X χ a b c ω = thgMixed k X χ b a c ω := by
  unfold thgMixed
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  ring

/-- Symmetry of the trilinear form in its last two slots. -/
theorem thgMixed_comm₂₃ (k : ℝ) (X : Set R3) (χ a b c : R3 → ℂ) (ω : R3) :
    thgMixed k X χ a b c ω = thgMixed k X χ a c b ω := by
  unfold thgMixed
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  ring

/-- **Exact three-wave cubic structure:** the THG data of a superposed fundamental field
`ε₁ a + ε₂ b + ε₃ c` is the ten-term cubic polynomial in `(ε₁, ε₂, ε₃)` whose coefficients are
values of the trilinear form. -/
theorem thgData_three_wave (k : ℝ) {X : Set R3} {χ a b c : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb Mc : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb)
    (hc : BoundedOn X c Mc) (ε₁ ε₂ ε₃ : ℂ) :
    thgData k X χ (fun x => ε₁ * a x + ε₂ * b x + ε₃ * c x) ω =
      ε₁ ^ 3 * thgMixed k X χ a a a ω + ε₂ ^ 3 * thgMixed k X χ b b b ω +
        ε₃ ^ 3 * thgMixed k X χ c c c ω + 3 * ε₁ ^ 2 * ε₂ * thgMixed k X χ a a b ω +
        3 * ε₁ ^ 2 * ε₃ * thgMixed k X χ a a c ω + 3 * ε₁ * ε₂ ^ 2 * thgMixed k X χ a b b ω +
        3 * ε₂ ^ 2 * ε₃ * thgMixed k X χ b b c ω + 3 * ε₁ * ε₃ ^ 2 * thgMixed k X χ a c c ω +
        3 * ε₂ * ε₃ ^ 2 * thgMixed k X χ b c c ω + 6 * ε₁ * ε₂ * ε₃ * thgMixed k X χ a b c ω := by
  set F : (R3 → ℂ) → (R3 → ℂ) → (R3 → ℂ) → R3 → ℂ :=
    fun p q r x => planeWaveFun (-(3 * k)) ω x * (χ x * (p x * q x * r x)) with hF
  have hI : ∀ {p q r : R3 → ℂ} {Mp Mq Mr : ℝ}, BoundedOn X p Mp → BoundedOn X q Mq →
      BoundedOn X r Mr → ∀ e : ℂ,
      Integrable (fun x => e * F p q r x) ((volume : Measure R3).restrict X) :=
    fun hp hq hr e => (integrable_thgMixed_integrand k ω hχ hp hq hr).const_mul e
  have hM : ∀ p q r : R3 → ℂ, thgMixed k X χ p q r ω = ∫ x in X, F p q r x := fun _ _ _ => rfl
  have h1 := hI ha ha ha (ε₁ ^ 3)
  have h2 := hI hb hb hb (ε₂ ^ 3)
  have h3 := hI hc hc hc (ε₃ ^ 3)
  have h4 := hI ha ha hb (3 * ε₁ ^ 2 * ε₂)
  have h5 := hI ha ha hc (3 * ε₁ ^ 2 * ε₃)
  have h6 := hI ha hb hb (3 * ε₁ * ε₂ ^ 2)
  have h7 := hI hb hb hc (3 * ε₂ ^ 2 * ε₃)
  have h8 := hI ha hc hc (3 * ε₁ * ε₃ ^ 2)
  have h9 := hI hb hc hc (3 * ε₂ * ε₃ ^ 2)
  have h10 := hI ha hb hc (6 * ε₁ * ε₂ * ε₃)
  have hsum : thgData k X χ (fun x => ε₁ * a x + ε₂ * b x + ε₃ * c x) ω =
      ∫ x in X, (ε₁ ^ 3 * F a a a x + ε₂ ^ 3 * F b b b x + ε₃ ^ 3 * F c c c x +
        3 * ε₁ ^ 2 * ε₂ * F a a b x + 3 * ε₁ ^ 2 * ε₃ * F a a c x +
        3 * ε₁ * ε₂ ^ 2 * F a b b x + 3 * ε₂ ^ 2 * ε₃ * F b b c x +
        3 * ε₁ * ε₃ ^ 2 * F a c c x + 3 * ε₂ * ε₃ ^ 2 * F b c c x +
        6 * ε₁ * ε₂ * ε₃ * F a b c x) := by
    unfold thgData
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF]
    ring
  rw [hsum, integral_add ?_ h10, integral_add ?_ h9, integral_add ?_ h8, integral_add ?_ h7,
    integral_add ?_ h6, integral_add ?_ h5, integral_add ?_ h4, integral_add ?_ h3,
    integral_add h1 h2]
  · simp only [hM, integral_const_mul]
  all_goals
    have S2 := Integrable.add h1 h2
    have S3 := Integrable.add S2 h3
    have S4 := Integrable.add S3 h4
    have S5 := Integrable.add S4 h5
    have S6 := Integrable.add S5 h6
    have S7 := Integrable.add S6 h7
    have S8 := Integrable.add S7 h8
    have S9 := Integrable.add S8 h9
    first | exact S2 | exact S3 | exact S4 | exact S5 | exact S6 | exact S7 | exact S8 | exact S9

/-- Derivative at `0` of a cubic polynomial: the linear coefficient. -/
theorem deriv_cubic_at_zero (A B C D : ℂ) :
    deriv (fun s : ℂ => s ^ 3 * A + s ^ 2 * B + s * C + D) 0 = C := by
  have h : HasDerivAt (fun s : ℂ => s ^ 3 * A + s ^ 2 * B + s * C + D)
      ((3 : ℕ) * (0 : ℂ) ^ (3 - 1) * A + (2 : ℕ) * (0 : ℂ) ^ (2 - 1) * B + 1 * C) 0 :=
    (HasDerivAt.add (HasDerivAt.add ((hasDerivAt_pow 3 (0 : ℂ)).mul_const A)
      ((hasDerivAt_pow 2 (0 : ℂ)).mul_const B)) ((hasDerivAt_id (0 : ℂ)).mul_const C)).add_const D
  rw [h.deriv]
  norm_num

/-- **Higher-order linearization:** the mixed third derivative `∂³/∂ε₃∂ε₂∂ε₁` of the THG data
at `ε = 0` is six times the three-wave interaction form. -/
theorem thgData_mixed_deriv (k : ℝ) {X : Set R3} {χ a b c : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb Mc : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb)
    (hc : BoundedOn X c Mc) :
    deriv (fun r : ℂ => deriv (fun t : ℂ => deriv (fun s : ℂ =>
        thgData k X χ (fun x => s * a x + t * b x + r * c x) ω) 0) 0) 0 =
      6 * thgMixed k X χ a b c ω := by
  have hexp := thgData_three_wave k ω hχ ha hb hc
  have h1 : ∀ t r : ℂ, deriv (fun s : ℂ =>
      thgData k X χ (fun x => s * a x + t * b x + r * c x) ω) 0 =
      3 * t ^ 2 * thgMixed k X χ a b b ω + 3 * r ^ 2 * thgMixed k X χ a c c ω +
        6 * t * r * thgMixed k X χ a b c ω := by
    intro t r
    have he : (fun s : ℂ => thgData k X χ (fun x => s * a x + t * b x + r * c x) ω) =
        fun s => s ^ 3 * thgMixed k X χ a a a ω +
          s ^ 2 * (3 * t * thgMixed k X χ a a b ω + 3 * r * thgMixed k X χ a a c ω) +
          s * (3 * t ^ 2 * thgMixed k X χ a b b ω + 3 * r ^ 2 * thgMixed k X χ a c c ω +
            6 * t * r * thgMixed k X χ a b c ω) +
          (t ^ 3 * thgMixed k X χ b b b ω + r ^ 3 * thgMixed k X χ c c c ω +
            3 * t ^ 2 * r * thgMixed k X χ b b c ω + 3 * t * r ^ 2 * thgMixed k X χ b c c ω) := by
      funext s
      rw [hexp]
      ring
    rw [he, deriv_cubic_at_zero]
  simp_rw [h1]
  have h2 : ∀ r : ℂ, deriv (fun t : ℂ => 3 * t ^ 2 * thgMixed k X χ a b b ω +
      3 * r ^ 2 * thgMixed k X χ a c c ω + 6 * t * r * thgMixed k X χ a b c ω) 0 =
      6 * r * thgMixed k X χ a b c ω := by
    intro r
    have he : (fun t : ℂ => 3 * t ^ 2 * thgMixed k X χ a b b ω +
        3 * r ^ 2 * thgMixed k X χ a c c ω + 6 * t * r * thgMixed k X χ a b c ω) =
        fun t => t ^ 3 * 0 + t ^ 2 * (3 * thgMixed k X χ a b b ω) +
          t * (6 * r * thgMixed k X χ a b c ω) + 3 * r ^ 2 * thgMixed k X χ a c c ω := by
      funext t
      ring
    rw [he, deriv_cubic_at_zero]
  simp_rw [h2]
  have he : (fun r : ℂ => 6 * r * thgMixed k X χ a b c ω) =
      fun r => r ^ 3 * 0 + r ^ 2 * 0 + r * (6 * thgMixed k X χ a b c ω) + 0 := by
    funext r
    ring
  rw [he, deriv_cubic_at_zero]

/-- **Multi-amplitude polarization:** with the four sign patterns `a ± b ± c`,
`T(a,b,c) = (D(a+b+c) - D(a+b-c) - D(a-b+c) + D(a-b-c)) / 24`; every other monomial of the
cubic cancels exactly. -/
theorem thgMixed_eq_polarization (k : ℝ) {X : Set R3} {χ a b c : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb Mc : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb)
    (hc : BoundedOn X c Mc) :
    thgMixed k X χ a b c ω =
      (thgData k X χ (fun x => a x + b x + c x) ω - thgData k X χ (fun x => a x + b x - c x) ω -
        thgData k X χ (fun x => a x - b x + c x) ω +
        thgData k X χ (fun x => a x - b x - c x) ω) / 24 := by
  have I1 := integrable_thgMixed_integrand k ω hχ ((ha.add hb).add hc) ((ha.add hb).add hc)
    ((ha.add hb).add hc)
  have I2 := integrable_thgMixed_integrand k ω hχ ((ha.add hb).sub hc) ((ha.add hb).sub hc)
    ((ha.add hb).sub hc)
  have I3 := integrable_thgMixed_integrand k ω hχ ((ha.sub hb).add hc) ((ha.sub hb).add hc)
    ((ha.sub hb).add hc)
  have I4 := integrable_thgMixed_integrand k ω hχ ((ha.sub hb).sub hc) ((ha.sub hb).sub hc)
    ((ha.sub hb).sub hc)
  simp only [thgData_eq_thgMixed]
  unfold thgMixed
  have key : ∀ f₁ f₂ f₃ f₄ : R3 → ℂ, Integrable f₁ ((volume : Measure R3).restrict X) →
      Integrable f₂ ((volume : Measure R3).restrict X) →
      Integrable f₃ ((volume : Measure R3).restrict X) →
      Integrable f₄ ((volume : Measure R3).restrict X) →
      ∫ x in X, (f₁ x - f₂ x - f₃ x + f₄ x) =
        (∫ x in X, f₁ x) - (∫ x in X, f₂ x) - (∫ x in X, f₃ x) + ∫ x in X, f₄ x := by
    intro f₁ f₂ f₃ f₄ i₁ i₂ i₃ i₄
    rw [integral_add ?_ i₄, integral_sub ?_ i₃, integral_sub i₁ i₂]
    · exact Integrable.sub i₁ i₂
    · exact Integrable.sub (Integrable.sub i₁ i₂) i₃
  beta_reduce
  rw [← key _ _ _ _ I1 I2 I3 I4, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

/-- **Superposition of linear fundamental fields:** solutions of `u = f + K u` superpose, so the
three-wave structure applies to physical (total linear) fundamental fields. -/
theorem lippmannSchwinger_superposition₃ {E : Type*} [AddCommGroup E] [Module ℂ E]
    (K : E →ₗ[ℂ] E) {f₁ f₂ f₃ u₁ u₂ u₃ : E} (h₁ : u₁ = f₁ + K u₁) (h₂ : u₂ = f₂ + K u₂)
    (h₃ : u₃ = f₃ + K u₃) (ε₁ ε₂ ε₃ : ℂ) :
    ε₁ • u₁ + ε₂ • u₂ + ε₃ • u₃ =
      (ε₁ • f₁ + ε₂ • f₂ + ε₃ • f₃) + K (ε₁ • u₁ + ε₂ • u₂ + ε₃ • u₃) := by
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  conv_lhs => rw [h₁, h₂, h₃]
  simp only [smul_add]
  abel

/-- If `u = f + K u` has unique solutions, the total field of a three-wave incident field is the
superposition of the single-wave total fields. -/
theorem lippmannSchwinger_superposition₃_unique {E : Type*} [AddCommGroup E] [Module ℂ E]
    (K : E →ₗ[ℂ] E) (hinj : ∀ v : E, v = K v → v = 0) {f₁ f₂ f₃ u₁ u₂ u₃ u : E}
    (h₁ : u₁ = f₁ + K u₁) (h₂ : u₂ = f₂ + K u₂) (h₃ : u₃ = f₃ + K u₃) (ε₁ ε₂ ε₃ : ℂ)
    (hu : u = (ε₁ • f₁ + ε₂ • f₂ + ε₃ • f₃) + K u) :
    u = ε₁ • u₁ + ε₂ • u₂ + ε₃ • u₃ := by
  have hs := lippmannSchwinger_superposition₃ K h₁ h₂ h₃ ε₁ ε₂ ε₃
  have h0 : u - (ε₁ • u₁ + ε₂ • u₂ + ε₃ • u₃) = K (u - (ε₁ • u₁ + ε₂ • u₂ + ε₃ • u₃)) := by
    rw [map_sub]
    conv_lhs => rw [hu, hs]
    abel
  exact sub_eq_zero.mp (hinj _ h0)

end ThreeWave

/-! ### Section 2: Triple-sum-frequency Fourier data, coverage and the Ewald slice -/

section SumFrequency

/-- Triple-sum-frequency momentum transfer `(k / 2π) (3ω - d₁ - d₂ - d₃)`. -/
def triFreqTransfer (k : ℝ) (ω d₁ d₂ d₃ : R3) : R3 :=
  (k / (2 * Real.pi)) • ((3 : ℝ) • ω - d₁ - d₂ - d₃)

/-- **Triple-sum-frequency Fourier identity:** for incident plane waves `e^{ik⟨x,dᵢ⟩}` the
three-wave interaction form is `𝓕(1_X χ)` at the triple-sum-frequency transfer. -/
theorem thgMixed_planeWave_eq_fourier (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (χ : R3 → ℂ) (ω d₁ d₂ d₃ : R3) :
    thgMixed k X χ (planeWaveFun k d₁) (planeWaveFun k d₂) (planeWaveFun k d₃) ω =
      𝓕 (X.indicator χ) (triFreqTransfer k ω d₁ d₂ d₃) := by
  unfold thgMixed
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [Set.indicator_of_mem hx, planeWaveFun, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, triFreqTransfer, real_inner_smul_right, inner_sub_right]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc Complex.exp (Complex.I * ((-(3 * k) : ℝ) : ℂ) * (⟪x, ω⟫ : ℂ)) *
          (χ x * (Complex.exp (Complex.I * (k : ℂ) * (⟪x, d₁⟫ : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (⟪x, d₂⟫ : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (⟪x, d₃⟫ : ℂ))))
        = Complex.exp (Complex.I * ((-(3 * k) : ℝ) : ℂ) * (⟪x, ω⟫ : ℂ) +
            Complex.I * (k : ℂ) * (⟪x, d₁⟫ : ℂ) + Complex.I * (k : ℂ) * (⟪x, d₂⟫ : ℂ) +
            Complex.I * (k : ℂ) * (⟪x, d₃⟫ : ℂ)) * χ x := by
          rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
      _ = _ := by
          congr 1
          congr 1
          push_cast
          field_simp
          ring
  · simp [Set.indicator_of_notMem hx]

/-- Every vector of norm at most `2` is a difference of two unit vectors in `ℝ³`. -/
theorem exists_unit_sub_eq {w : R3} (hw : ‖w‖ ≤ 2) :
    ∃ ω d : R3, ‖ω‖ = 1 ∧ ‖d‖ = 1 ∧ ω - d = w := by
  obtain ⟨e, he1, hew⟩ : ∃ e : R3, ‖e‖ = 1 ∧ ⟪w, e⟫ = 0 := by
    by_cases hw0 : w = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hw0]⟩
    · have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp⟩
      have hfr : Module.finrank ℝ (ℝ ∙ w)ᗮ = 2 :=
        Submodule.finrank_orthogonal_span_singleton hw0
      obtain ⟨v, hv⟩ : ∃ v : (ℝ ∙ w)ᗮ, v ≠ 0 :=
        Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hfr]; norm_num)
      have hv' : (v : R3) ≠ 0 := by simpa using hv
      refine ⟨‖(v : R3)‖⁻¹ • (v : R3), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
      · rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2,
          mul_zero]
  set s := Real.sqrt (1 - ‖w‖ ^ 2 / 4)
  have hs : s ^ 2 = 1 - ‖w‖ ^ 2 / 4 := Real.sq_sqrt (by nlinarith [norm_nonneg w])
  have hunit : ∀ c : ℝ, c ^ 2 = 1 / 4 → ‖c • w + s • e‖ = 1 := by
    intro c hc
    have hsq : ‖c • w + s • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hew, he1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hc, hs]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
  refine ⟨(1 / 2 : ℝ) • w + s • e, (-(1 / 2) : ℝ) • w + s • e, hunit _ (by norm_num),
    hunit _ (by norm_num), ?_⟩
  module

theorem norm_triFreqTransfer_le {k : ℝ} (hk : 0 < k) {ω d₁ d₂ d₃ : R3} (hω : ‖ω‖ = 1)
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hd₃ : ‖d₃‖ = 1) :
    ‖triFreqTransfer k ω d₁ d₂ d₃‖ ≤ 3 * k / Real.pi := by
  have h6 : ‖(3 : ℝ) • ω - d₁ - d₂ - d₃‖ ≤ 6 := by
    calc ‖(3 : ℝ) • ω - d₁ - d₂ - d₃‖ ≤ ‖(3 : ℝ) • ω - d₁ - d₂‖ + ‖d₃‖ := norm_sub_le _ _
      _ ≤ ‖(3 : ℝ) • ω - d₁‖ + ‖d₂‖ + ‖d₃‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖(3 : ℝ) • ω‖ + ‖d₁‖ + ‖d₂‖ + ‖d₃‖ := by gcongr; exact norm_sub_le _ _
      _ = 6 := by rw [norm_smul, hω, hd₁, hd₂, hd₃]; norm_num
  have hc : 0 ≤ k / (2 * Real.pi) := by positivity
  rw [triFreqTransfer, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc k / (2 * Real.pi) * ‖(3 : ℝ) • ω - d₁ - d₂ - d₃‖ ≤ k / (2 * Real.pi) * 6 :=
        mul_le_mul_of_nonneg_left h6 hc
    _ = 3 * k / Real.pi := by field_simp; ring

theorem exists_triFreqTransfer_eq {k : ℝ} (hk : 0 < k) {ξ : R3}
    (hξ : ‖ξ‖ ≤ 3 * k / Real.pi) :
    ∃ ω d : R3, ‖ω‖ = 1 ∧ ‖d‖ = 1 ∧ triFreqTransfer k ω d d d = ξ := by
  have hpi := Real.pi_pos
  have hw : ‖(2 * Real.pi / (3 * k)) • ξ‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 2 * Real.pi / (3 * k) * ‖ξ‖ ≤ 2 * Real.pi / (3 * k) * (3 * k / Real.pi) :=
          mul_le_mul_of_nonneg_left hξ (by positivity)
      _ = 2 := by field_simp
  obtain ⟨ω, d, hω, hd, hωd⟩ := exists_unit_sub_eq hw
  refine ⟨ω, d, hω, hd, ?_⟩
  have h3 : (3 : ℝ) • ω - d - d - d = (3 : ℝ) • (ω - d) := by module
  rw [triFreqTransfer, h3, hωd, smul_smul, smul_smul]
  have hc : k / (2 * Real.pi) * 3 * (2 * Real.pi / (3 * k)) = 1 := by field_simp
  rw [hc, one_smul]

/-- The set of triple-sum-frequency transfers reachable from unit `ω, d₁, d₂, d₃`. -/
def triFreqCoverage (k : ℝ) : Set R3 :=
  {ξ | ∃ ω d₁ d₂ d₃ : R3, ‖ω‖ = 1 ∧ ‖d₁‖ = 1 ∧ ‖d₂‖ = 1 ∧ ‖d₃‖ = 1 ∧
    triFreqTransfer k ω d₁ d₂ d₃ = ξ}

/-- **Exact triple-sum-frequency coverage:** the observable Fourier set is the closed ball of
radius `3k/π` (in Mathlib's `e^{-2πi⟨x,ξ⟩}` convention, i.e. wavenumbers up to `6k`). -/
theorem triFreqCoverage_eq_closedBall {k : ℝ} (hk : 0 < k) :
    triFreqCoverage k = closedBall (0 : R3) (3 * k / Real.pi) := by
  ext ξ
  simp only [triFreqCoverage, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨ω, d₁, d₂, d₃, hω, hd₁, hd₂, hd₃, rfl⟩
    exact norm_triFreqTransfer_le hk hω hd₁ hd₂ hd₃
  · intro hξ
    obtain ⟨ω, d, hω, hd, h⟩ := exists_triFreqTransfer_eq hk hξ
    exact ⟨ω, d, d, d, hω, hd, hd, hd, h⟩

/-- **Ewald slice** of collinear incidence `d₁ = d₂ = d₃ = d`: the transfers over unit `ω`. -/
def thgEwaldSlice (k : ℝ) (d : R3) : Set R3 :=
  {ξ | ∃ ω : R3, ‖ω‖ = 1 ∧ triFreqTransfer k ω d d d = ξ}

/-- **The THG Ewald slice is a sphere:** for one incident direction `d`, the observable
transfers form exactly the sphere of radius `3k/2π` centred at `-(3k/2π) d`. -/
theorem thgEwaldSlice_eq_sphere {k : ℝ} (hk : 0 < k) (d : R3) :
    thgEwaldSlice k d = sphere (-((3 * k / (2 * Real.pi)) • d)) (3 * k / (2 * Real.pi)) := by
  have hc : 0 < 3 * k / (2 * Real.pi) := by positivity
  have htr : ∀ ω : R3, triFreqTransfer k ω d d d =
      (3 * k / (2 * Real.pi)) • ω - (3 * k / (2 * Real.pi)) • d := by
    intro ω
    rw [triFreqTransfer]
    have h3 : (3 : ℝ) • ω - d - d - d = (3 : ℝ) • ω - (3 : ℝ) • d := by module
    rw [h3, smul_sub, smul_smul, smul_smul]
    congr 2 <;> ring
  ext ξ
  simp only [thgEwaldSlice, Set.mem_ofPred_eq, mem_sphere_iff_norm, sub_neg_eq_add]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    rw [htr, sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hω, mul_one]
  · intro hξ
    refine ⟨(3 * k / (2 * Real.pi))⁻¹ • (ξ + (3 * k / (2 * Real.pi)) • d), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc, hξ, inv_mul_cancel₀ hc.ne']
    · rw [htr, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_sub_cancel_right]

end SumFrequency

/-! ### Section 3: Linear background scattering floor and stability -/

section Stability

/-- Pointwise background bound for a product of three perturbed unimodular factors:
`‖∏(pᵢ + sᵢ) - ∏ pᵢ‖ ≤ ∏(1 + σᵢ) - 1`. -/
theorem norm_mul₃_add_sub_le {p₁ p₂ p₃ s₁ s₂ s₃ : ℂ} {σ₁ σ₂ σ₃ : ℝ} (hp₁ : ‖p₁‖ = 1)
    (hp₂ : ‖p₂‖ = 1) (hp₃ : ‖p₃‖ = 1) (hs₁ : ‖s₁‖ ≤ σ₁) (hs₂ : ‖s₂‖ ≤ σ₂) (hs₃ : ‖s₃‖ ≤ σ₃) :
    ‖(p₁ + s₁) * (p₂ + s₂) * (p₃ + s₃) - p₁ * p₂ * p₃‖ ≤ (1 + σ₁) * (1 + σ₂) * (1 + σ₃) - 1 := by
  have hσ₁ : 0 ≤ σ₁ := (norm_nonneg _).trans hs₁
  have hσ₂ : 0 ≤ σ₂ := (norm_nonneg _).trans hs₂
  have hσ₃ : 0 ≤ σ₃ := (norm_nonneg _).trans hs₃
  have hq₂ : ‖p₂ + s₂‖ ≤ 1 + σ₂ := (norm_add_le _ _).trans (by rw [hp₂]; gcongr)
  have hq₃ : ‖p₃ + s₃‖ ≤ 1 + σ₃ := (norm_add_le _ _).trans (by rw [hp₃]; gcongr)
  have heq : (p₁ + s₁) * (p₂ + s₂) * (p₃ + s₃) - p₁ * p₂ * p₃ =
      s₁ * ((p₂ + s₂) * (p₃ + s₃)) + p₁ * (s₂ * (p₃ + s₃)) + p₁ * (p₂ * s₃) := by ring
  rw [heq]
  calc ‖s₁ * ((p₂ + s₂) * (p₃ + s₃)) + p₁ * (s₂ * (p₃ + s₃)) + p₁ * (p₂ * s₃)‖
      ≤ ‖s₁ * ((p₂ + s₂) * (p₃ + s₃))‖ + ‖p₁ * (s₂ * (p₃ + s₃))‖ + ‖p₁ * (p₂ * s₃)‖ :=
        norm_add₃_le
    _ ≤ σ₁ * ((1 + σ₂) * (1 + σ₃)) + 1 * (σ₂ * (1 + σ₃)) + 1 * (1 * σ₃) := by
        simp only [norm_mul, hp₁, hp₂]
        gcongr
    _ = (1 + σ₁) * (1 + σ₂) * (1 + σ₃) - 1 := by ring

/-- **Born floor with a linear background:** if the fundamental fields are plane waves plus
scattered parts bounded by `σᵢ` on `X`, the trilinear form equals the triple-sum-frequency
Fourier datum up to `((1+σ₁)(1+σ₂)(1+σ₃) - 1) ‖χ‖_{L¹(X)}`. -/
theorem norm_thgMixed_totalField_sub_fourier_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ : R3 → ℂ} (hχ : IntegrableOn χ X) (ω d₁ d₂ d₃ : R3) {s₁ s₂ s₃ : R3 → ℂ}
    {σ₁ σ₂ σ₃ : ℝ} (hs₁ : BoundedOn X s₁ σ₁) (hs₂ : BoundedOn X s₂ σ₂)
    (hs₃ : BoundedOn X s₃ σ₃) :
    ‖thgMixed k X χ (fun x => planeWaveFun k d₁ x + s₁ x) (fun x => planeWaveFun k d₂ x + s₂ x)
        (fun x => planeWaveFun k d₃ x + s₃ x) ω -
        𝓕 (X.indicator χ) (triFreqTransfer k ω d₁ d₂ d₃)‖ ≤
      ((1 + σ₁) * (1 + σ₂) * (1 + σ₃) - 1) * ∫ x in X, ‖χ x‖ := by
  rw [← thgMixed_planeWave_eq_fourier k hX]
  have hI1 := integrable_thgMixed_integrand k ω hχ ((boundedOn_planeWave X k d₁).add hs₁)
    ((boundedOn_planeWave X k d₂).add hs₂) ((boundedOn_planeWave X k d₃).add hs₃)
  have hI2 := integrable_thgMixed_integrand k ω hχ (boundedOn_planeWave X k d₁)
    (boundedOn_planeWave X k d₂) (boundedOn_planeWave X k d₃)
  unfold thgMixed
  rw [← integral_sub hI1 hI2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hχ.norm.const_mul _) ?_
  filter_upwards [hs₁.2, hs₂.2, hs₃.2] with x h1 h2 h3
  have heq : planeWaveFun (-(3 * k)) ω x * (χ x * ((planeWaveFun k d₁ x + s₁ x) *
        (planeWaveFun k d₂ x + s₂ x) * (planeWaveFun k d₃ x + s₃ x))) -
      planeWaveFun (-(3 * k)) ω x * (χ x * (planeWaveFun k d₁ x * planeWaveFun k d₂ x *
        planeWaveFun k d₃ x)) =
      planeWaveFun (-(3 * k)) ω x * χ x * ((planeWaveFun k d₁ x + s₁ x) *
        (planeWaveFun k d₂ x + s₂ x) * (planeWaveFun k d₃ x + s₃ x) -
        planeWaveFun k d₁ x * planeWaveFun k d₂ x * planeWaveFun k d₃ x) := by ring
  rw [heq, norm_mul, norm_mul, norm_planeWaveFun, one_mul, mul_comm]
  gcongr
  exact norm_mul₃_add_sub_le (norm_planeWaveFun k d₁ x) (norm_planeWaveFun k d₂ x)
    (norm_planeWaveFun k d₃ x) h1 h2 h3

/-- **Forward Lipschitz stability** of the trilinear form in the susceptibility. -/
theorem norm_thgMixed_sub_le (k : ℝ) {X : Set R3} {χ χ' a b c : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) (hχ' : IntegrableOn χ' X) {Ma Mb Mc : ℝ} (ha : BoundedOn X a Ma)
    (hb : BoundedOn X b Mb) (hc : BoundedOn X c Mc) :
    ‖thgMixed k X χ a b c ω - thgMixed k X χ' a b c ω‖ ≤
      Ma * Mb * Mc * ∫ x in X, ‖χ x - χ' x‖ := by
  unfold thgMixed
  rw [← integral_sub (integrable_thgMixed_integrand k ω hχ ha hb hc)
    (integrable_thgMixed_integrand k ω hχ' ha hb hc), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((Integrable.sub hχ hχ').norm.const_mul _) ?_
  filter_upwards [ha.2, hb.2, hc.2] with x hax hbx hcx
  have heq : planeWaveFun (-(3 * k)) ω x * (χ x * (a x * b x * c x)) -
      planeWaveFun (-(3 * k)) ω x * (χ' x * (a x * b x * c x)) =
      planeWaveFun (-(3 * k)) ω x * (a x * b x * c x) * (χ x - χ' x) := by ring
  rw [heq, norm_mul, norm_mul, norm_planeWaveFun, one_mul, norm_mul, norm_mul]
  have hMa : 0 ≤ Ma := (norm_nonneg _).trans hax
  have hMb : 0 ≤ Mb := (norm_nonneg _).trans hbx
  gcongr

/-- Four-term triangle inequality used by the four-sign polarization. -/
theorem norm_sub_sub_add_le (p q r t : ℂ) : ‖p - q - r + t‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖t‖ := by
  calc ‖p - q - r + t‖ ≤ ‖p - q - r‖ + ‖t‖ := norm_add_le _ _
    _ ≤ ‖p - q‖ + ‖r‖ + ‖t‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖t‖ := by gcongr; exact norm_sub_le _ _

/-- **Lipschitz stability of the Fourier data map:** the triple-sum-frequency Fourier datum moves
by at most `1/24` of the total change in the four polarization data `D(p₁ ± p₂ ± p₃)`. -/
theorem norm_fourier_sub_le_polarization (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ χ' : R3 → ℂ} (hχ : IntegrableOn χ X) (hχ' : IntegrableOn χ' X) (ω d₁ d₂ d₃ : R3) :
    ‖𝓕 (X.indicator χ) (triFreqTransfer k ω d₁ d₂ d₃) -
        𝓕 (X.indicator χ') (triFreqTransfer k ω d₁ d₂ d₃)‖ ≤
      (‖thgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
            planeWaveFun k d₃ x) ω -
          thgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
            planeWaveFun k d₃ x) ω‖ +
        ‖thgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
            planeWaveFun k d₃ x) ω -
          thgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
            planeWaveFun k d₃ x) ω‖ +
        ‖thgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
            planeWaveFun k d₃ x) ω -
          thgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
            planeWaveFun k d₃ x) ω‖ +
        ‖thgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
            planeWaveFun k d₃ x) ω -
          thgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
            planeWaveFun k d₃ x) ω‖) / 24 := by
  have hb₁ := boundedOn_planeWave X k d₁
  have hb₂ := boundedOn_planeWave X k d₂
  have hb₃ := boundedOn_planeWave X k d₃
  rw [← thgMixed_planeWave_eq_fourier k hX, ← thgMixed_planeWave_eq_fourier k hX,
    thgMixed_eq_polarization k ω hχ hb₁ hb₂ hb₃, thgMixed_eq_polarization k ω hχ' hb₁ hb₂ hb₃]
  generalize thgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
    planeWaveFun k d₃ x) ω = A
  generalize thgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
    planeWaveFun k d₃ x) ω = B
  generalize thgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
    planeWaveFun k d₃ x) ω = C
  generalize thgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
    planeWaveFun k d₃ x) ω = D
  generalize thgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
    planeWaveFun k d₃ x) ω = A'
  generalize thgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
    planeWaveFun k d₃ x) ω = B'
  generalize thgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
    planeWaveFun k d₃ x) ω = C'
  generalize thgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
    planeWaveFun k d₃ x) ω = D'
  have h : (A - B - C + D) / 24 - (A' - B' - C' + D') / 24 =
      ((A - A') - (B - B') - (C - C') + (D - D')) / 24 := by ring
  rw [h, norm_div, show ‖(24 : ℂ)‖ = 24 by simp]
  gcongr
  exact norm_sub_sub_add_le _ _ _ _

/-- Polarization estimator from four (noisy) THG measurements. -/
def thgEstimator (Dpp Dpm Dmp Dmm : ℂ) : ℂ := (Dpp - Dpm - Dmp + Dmm) / 24

/-- Noise propagation of the polarization estimator: four data each within `δ` give the
polarization combination within `δ / 6`. -/
theorem norm_thgEstimator_sub_le {Dpp Dpm Dmp Dmm A B C D : ℂ} {δ : ℝ} (hpp : ‖Dpp - A‖ ≤ δ)
    (hpm : ‖Dpm - B‖ ≤ δ) (hmp : ‖Dmp - C‖ ≤ δ) (hmm : ‖Dmm - D‖ ≤ δ) :
    ‖thgEstimator Dpp Dpm Dmp Dmm - (A - B - C + D) / 24‖ ≤ δ / 6 := by
  have h : thgEstimator Dpp Dpm Dmp Dmm - (A - B - C + D) / 24 =
      ((Dpp - A) - (Dpm - B) - (Dmp - C) + (Dmm - D)) / 24 := by rw [thgEstimator]; ring
  rw [h, norm_div, show ‖(24 : ℂ)‖ = 24 by simp]
  calc ‖(Dpp - A) - (Dpm - B) - (Dmp - C) + (Dmm - D)‖ / 24
      ≤ (‖Dpp - A‖ + ‖Dpm - B‖ + ‖Dmp - C‖ + ‖Dmm - D‖) / 24 := by
        gcongr
        exact norm_sub_sub_add_le _ _ _ _
    _ ≤ (δ + δ + δ + δ) / 24 := by gcongr
    _ = δ / 6 := by ring

/-- **Noisy triple-sum-frequency reconstruction:** from THG data `D(p₁ ± p₂ ± p₃)` measured to
accuracy `δ`, the polarization estimator recovers `𝓕(1_X χ)` at the triple-sum-frequency
transfer to accuracy `δ/6`. -/
theorem norm_thgEstimator_sub_fourier_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ : R3 → ℂ} (hχ : IntegrableOn χ X) (ω d₁ d₂ d₃ : R3) {Dpp Dpm Dmp Dmm : ℂ} {δ : ℝ}
    (hpp : ‖Dpp - thgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
      planeWaveFun k d₃ x) ω‖ ≤ δ)
    (hpm : ‖Dpm - thgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
      planeWaveFun k d₃ x) ω‖ ≤ δ)
    (hmp : ‖Dmp - thgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
      planeWaveFun k d₃ x) ω‖ ≤ δ)
    (hmm : ‖Dmm - thgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
      planeWaveFun k d₃ x) ω‖ ≤ δ) :
    ‖thgEstimator Dpp Dpm Dmp Dmm - 𝓕 (X.indicator χ) (triFreqTransfer k ω d₁ d₂ d₃)‖ ≤
      δ / 6 := by
  rw [← thgMixed_planeWave_eq_fourier k hX, thgMixed_eq_polarization k ω hχ
    (boundedOn_planeWave X k d₁) (boundedOn_planeWave X k d₂) (boundedOn_planeWave X k d₃)]
  exact norm_thgEstimator_sub_le hpp hpm hmp hmm

/-- **Noisy reconstruction with a linear background:** with total fundamental fields
`pᵢ + sᵢ` (`‖sᵢ‖ ≤ σᵢ` on `X`) and THG data measured to accuracy `δ`, the polarization
estimator recovers `𝓕(1_X χ)` at the triple-sum-frequency transfer to
`δ/6 + ((1+σ₁)(1+σ₂)(1+σ₃) - 1) ‖χ‖_{L¹(X)}`. -/
theorem norm_thgEstimator_totalField_sub_fourier_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ : R3 → ℂ} (hχ : IntegrableOn χ X) (ω d₁ d₂ d₃ : R3) {s₁ s₂ s₃ : R3 → ℂ}
    {σ₁ σ₂ σ₃ : ℝ} (hs₁ : BoundedOn X s₁ σ₁) (hs₂ : BoundedOn X s₂ σ₂)
    (hs₃ : BoundedOn X s₃ σ₃) {Dpp Dpm Dmp Dmm : ℂ} {δ : ℝ}
    (hpp : ‖Dpp - thgData k X χ (fun x => (planeWaveFun k d₁ x + s₁ x) +
      (planeWaveFun k d₂ x + s₂ x) + (planeWaveFun k d₃ x + s₃ x)) ω‖ ≤ δ)
    (hpm : ‖Dpm - thgData k X χ (fun x => (planeWaveFun k d₁ x + s₁ x) +
      (planeWaveFun k d₂ x + s₂ x) - (planeWaveFun k d₃ x + s₃ x)) ω‖ ≤ δ)
    (hmp : ‖Dmp - thgData k X χ (fun x => (planeWaveFun k d₁ x + s₁ x) -
      (planeWaveFun k d₂ x + s₂ x) + (planeWaveFun k d₃ x + s₃ x)) ω‖ ≤ δ)
    (hmm : ‖Dmm - thgData k X χ (fun x => (planeWaveFun k d₁ x + s₁ x) -
      (planeWaveFun k d₂ x + s₂ x) - (planeWaveFun k d₃ x + s₃ x)) ω‖ ≤ δ) :
    ‖thgEstimator Dpp Dpm Dmp Dmm - 𝓕 (X.indicator χ) (triFreqTransfer k ω d₁ d₂ d₃)‖ ≤
      δ / 6 + ((1 + σ₁) * (1 + σ₂) * (1 + σ₃) - 1) * ∫ x in X, ‖χ x‖ := by
  have hpol := thgMixed_eq_polarization k ω hχ ((boundedOn_planeWave X k d₁).add hs₁)
    ((boundedOn_planeWave X k d₂).add hs₂) ((boundedOn_planeWave X k d₃).add hs₃)
  have hfloor := norm_thgMixed_totalField_sub_fourier_le k hX hχ ω d₁ d₂ d₃ hs₁ hs₂ hs₃
  have hest := norm_thgEstimator_sub_le hpp hpm hmp hmm
  rw [← hpol] at hest
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hest hfloor)

end Stability

/-! ### Section 4: Uniqueness from multi-frequency THG data -/

section Uniqueness

/-- **Fourier uniqueness:** if two susceptibilities give the same plane-wave THG data
`D(p₁ ± p₂ ± p₃)` for every frequency `k > 0` and unit `ω, d₁, d₂, d₃`, then
`𝓕(1_X χ) = 𝓕(1_X χ')`. -/
theorem fourier_indicator_eq_of_thgData_eq {X : Set R3} (hX : MeasurableSet X)
    {χ χ' : R3 → ℂ} (hχ : IntegrableOn χ X) (hχ' : IntegrableOn χ' X)
    (h : ∀ k : ℝ, 0 < k → ∀ ω d₁ d₂ d₃ : R3, ‖ω‖ = 1 → ‖d₁‖ = 1 → ‖d₂‖ = 1 → ‖d₃‖ = 1 →
      ∀ ε η : ℂ, (ε = 1 ∨ ε = -1) → (η = 1 ∨ η = -1) →
      thgData k X χ (fun x => planeWaveFun k d₁ x + ε * planeWaveFun k d₂ x +
          η * planeWaveFun k d₃ x) ω =
        thgData k X χ' (fun x => planeWaveFun k d₁ x + ε * planeWaveFun k d₂ x +
          η * planeWaveFun k d₃ x) ω) :
    𝓕 (X.indicator χ) = 𝓕 (X.indicator χ') := by
  funext ξ
  set k : ℝ := Real.pi * ‖ξ‖ / 3 + 1
  have hk : 0 < k := by positivity
  have hξ : ‖ξ‖ ≤ 3 * k / Real.pi := by
    have hpi := Real.pi_pos
    rw [le_div_iff₀ hpi]
    dsimp only [k]
    nlinarith
  obtain ⟨ω, d, hω, hd, hξeq⟩ := exists_triFreqTransfer_eq hk hξ
  rw [← hξeq]
  have hle := norm_fourier_sub_le_polarization k hX hχ hχ' ω d d d
  have e : ∀ ε η : ℂ, (ε = 1 ∨ ε = -1) → (η = 1 ∨ η = -1) →
      ∀ f : R3 → ℂ, f = (fun x => planeWaveFun k d x + ε * planeWaveFun k d x +
        η * planeWaveFun k d x) → thgData k X χ f ω = thgData k X χ' f ω := by
    rintro ε η hε hη f rfl
    exact h k hk ω d d d hω hd hd hd ε η hε hη
  rw [e 1 1 (Or.inl rfl) (Or.inl rfl) (fun x => planeWaveFun k d x + planeWaveFun k d x +
      planeWaveFun k d x) (funext fun x => by ring),
    e 1 (-1) (Or.inl rfl) (Or.inr rfl) (fun x => planeWaveFun k d x + planeWaveFun k d x -
      planeWaveFun k d x) (funext fun x => by ring),
    e (-1) 1 (Or.inr rfl) (Or.inl rfl) (fun x => planeWaveFun k d x - planeWaveFun k d x +
      planeWaveFun k d x) (funext fun x => by ring),
    e (-1) (-1) (Or.inr rfl) (Or.inr rfl) (fun x => planeWaveFun k d x - planeWaveFun k d x -
      planeWaveFun k d x) (funext fun x => by ring)] at hle
  simp only [sub_self, norm_zero, add_zero, zero_div] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- A function in `L²_X` with `X` bounded is integrable on `X`. -/
theorem integrableOn_of_supportedL2 {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) :
    IntegrableOn (χ : L2R 3) X := by
  have hXfin : volume X < ⊤ := lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    isFiniteMeasure_restrict.mpr hXfin.ne
  exact ((Lp.memLp (χ : L2R 3)).restrict X).integrable (by norm_num)

theorem indicator_ae_eq_of_supportedL2 {X : Set R3} {hX : MeasurableSet X}
    (χ : SupportedL2 X hX) :
    X.indicator (χ : L2R 3) =ᵐ[volume] (χ : L2R 3) := by
  have h := spatialProj_coeFn X hX (χ : L2R 3)
  rw [spatialProj_apply_of_mem_supportedL2 X hX χ] at h
  exact h.symm

/-- **Uniqueness of the cubic susceptibility:** multi-frequency plane-wave THG data with the
four polarization sign patterns determine `χ ∈ L²_X` for every bounded measurable scatterer. -/
theorem eq_of_thgData_eq {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (χ χ' : SupportedL2 X hX)
    (h : ∀ k : ℝ, 0 < k → ∀ ω d₁ d₂ d₃ : R3, ‖ω‖ = 1 → ‖d₁‖ = 1 → ‖d₂‖ = 1 → ‖d₃‖ = 1 →
      ∀ ε η : ℂ, (ε = 1 ∨ ε = -1) → (η = 1 ∨ η = -1) →
      thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + ε * planeWaveFun k d₂ x +
          η * planeWaveFun k d₃ x) ω =
        thgData k X (χ' : L2R 3) (fun x => planeWaveFun k d₁ x + ε * planeWaveFun k d₂ x +
          η * planeWaveFun k d₃ x) ω) :
    χ = χ' := by
  have hF := fourier_indicator_eq_of_thgData_eq hX (integrableOn_of_supportedL2 hXsub χ)
    (integrableOn_of_supportedL2 hXsub χ') h
  have key : ∀ ψ : SupportedL2 X hX,
      𝓕 (X.indicator (ψ : L2R 3)) =ᵐ[volume] (𝓕 (ψ : L2R 3) : L2R 3) := by
    intro ψ
    have hae := indicator_ae_eq_of_supportedL2 ψ
    have hint : Integrable (X.indicator (ψ : L2R 3)) volume :=
      (integrable_indicator_iff hX).mpr (integrableOn_of_supportedL2 hXsub ψ)
    have hmem : MemLp (X.indicator (ψ : L2R 3)) 2 volume :=
      (Lp.memLp (ψ : L2R 3)).ae_eq hae.symm
    have hto : hmem.toLp _ = (ψ : L2R 3) := Lp.ext (hmem.coeFn_toLp.trans hae)
    have := fourier_ae_eq_L2_R3 hint hmem
    rwa [hto] at this
  have hL2 : (𝓕 (χ : L2R 3) : L2R 3) = 𝓕 (χ' : L2R 3) := by
    apply Lp.ext
    exact (key χ).symm.trans (hF ▸ key χ')
  have hinj : (χ : L2R 3) = χ' := by
    have hn := Lp.norm_fourier_eq ((χ : L2R 3) - (χ' : L2R 3))
    rw [FourierTransform.fourier_sub, hL2, sub_self, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)
  exact Subtype.ext hinj

end Uniqueness

/-! ### Section 5: The THG field: PDE, exterior equation and far field -/

section THGField

/-- Pointwise cube `u³` of a bounded fundamental field, as an `L^∞(X)` element. -/
def cubeField {X : Set R3} (u : LInfR3 X) : LInfR3 X :=
  ((((Lp.memLp u).mul (Lp.memLp u) (r := ∞))).mul (Lp.memLp u) (r := ∞)).toLp _

theorem cubeField_coeFn {X : Set R3} (u : LInfR3 X) :
    (cubeField u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => u x ^ 3 := by
  filter_upwards [((((Lp.memLp u).mul (Lp.memLp u) (r := ∞))).mul (Lp.memLp u)
    (r := ∞)).coeFn_toLp] with x hx
  rw [cubeField, hx]
  simp only [Pi.mul_apply]
  ring

/-- **Third-harmonic field** `v = (3k)² ∫_X G_{3k}(x - y) χ(y) u(y)³ dy`. -/
def thgField (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (χ : SupportedL2 X hX)
    (u : LInfR3 X) : R3 → ℂ :=
  helmholtzVolumeRaw (3 * k) χ (cubeField u)

/-- **Whole-space distributional THG equation** `Δ v + (3k)² v = -(3k)² χ u³`. -/
theorem thgField_distributional (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) (u : LInfR3 X)
    (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, thgField k χ u x * (Δ φ x + ((3 * k : ℝ) : ℂ) ^ 2 * φ x) =
      -(((3 * k : ℝ) : ℂ) ^ 2) * ∫ y in X, ((χ : L2R 3) y * u y ^ 3) * φ y := by
  rw [thgField, helmholtz_volumeRaw_distributional (3 * k) hR hXsub χ (cubeField u) φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [cubeField_coeFn u] with y hy
  rw [hy]

/-- **Classical exterior equation** `Δ v + (3k)² v = 0` outside the scatterer. -/
theorem thgField_exterior (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3}
    (hx₀ : R < ‖x₀‖) :
    Δ (thgField k χ u) x₀ + ((3 * k : ℝ) : ℂ) ^ 2 * thgField k χ u x₀ = 0 :=
  helmholtz_volumeRaw_exterior (3 * k) hR hXsub χ (cubeField u) hx₀

/-- **Far field of the third harmonic:**
`r e^{-3ikr} v(r ω) → ((3k)² / 4π) · thgData k X χ u ω` as `r → ∞`. -/
theorem tendsto_thgField_farField (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) (u : LInfR3 X)
    {ω : R3} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (-(Complex.I * ((3 * k : ℝ) : ℂ) * (r : ℂ))) *
        thgField k χ u (r • ω))
      atTop (𝓝 ((((3 * k) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        thgData k X (χ : L2R 3) (fun x => u x) ω)) := by
  have h := tendsto_farFieldAmplitude3D (3 * k) hR hXsub χ (cubeField u) hω
  convert h using 2
  · rfl
  · rw [farFieldAmplitude3D, thgData]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [cubeField_coeFn u] with y hy
    rw [hy, planeWaveFun]
    congr 2
    push_cast
    ring

end THGField

/-! ### Section 6: Capstone -/

/-- **THG cubic optical tomography capstone.** For a bounded scatterer `X ⊆ closedBall 0 R` and
cubic susceptibility `χ ∈ L²_X`:
(i) the third-harmonic field of any bounded fundamental field solves the distributional THG
equation and radiates the far field `((3k)²/4π) · thgData`;
(ii) for incident plane waves the trilinear term isolated by four-sign polarization is exactly
`𝓕(1_X χ)` at the triple-sum-frequency transfer; these transfers cover exactly the closed ball
of radius `3k/π`, and each collinear-incidence Ewald slice is the sphere of radius `3k/2π`
centred at `-(3k/2π) d`;
(iii) noisy data at accuracy `δ` give that Fourier datum to accuracy `δ/6`;
(iv) multi-frequency plane-wave THG data determine `χ`. -/
theorem thg_cubic_optical_tomography_capstone {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) :
    (∀ (k : ℝ) (u : LInfR3 X) (φ : 𝓢(R3, ℂ)),
      ∫ x : R3, thgField k χ u x * (Δ φ x + ((3 * k : ℝ) : ℂ) ^ 2 * φ x) =
        -(((3 * k : ℝ) : ℂ) ^ 2) * ∫ y in X, ((χ : L2R 3) y * u y ^ 3) * φ y) ∧
    (∀ (k : ℝ) (u : LInfR3 X) (ω : R3), ‖ω‖ = 1 →
      Tendsto (fun r : ℝ =>
          (r : ℂ) * Complex.exp (-(Complex.I * ((3 * k : ℝ) : ℂ) * (r : ℂ))) *
            thgField k χ u (r • ω))
        atTop (𝓝 ((((3 * k) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          thgData k X (χ : L2R 3) (fun x => u x) ω))) ∧
    (∀ (k : ℝ) (ω d₁ d₂ d₃ : R3),
      (thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
          planeWaveFun k d₃ x) ω -
        thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
          planeWaveFun k d₃ x) ω -
        thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
          planeWaveFun k d₃ x) ω +
        thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
          planeWaveFun k d₃ x) ω) / 24 =
        𝓕 (X.indicator (χ : L2R 3)) (triFreqTransfer k ω d₁ d₂ d₃)) ∧
    (∀ k : ℝ, 0 < k → triFreqCoverage k = closedBall (0 : R3) (3 * k / Real.pi)) ∧
    (∀ k : ℝ, 0 < k → ∀ d : R3,
      thgEwaldSlice k d = sphere (-((3 * k / (2 * Real.pi)) • d)) (3 * k / (2 * Real.pi))) ∧
    (∀ (k : ℝ) (ω d₁ d₂ d₃ : R3) (Dpp Dpm Dmp Dmm : ℂ) (δ : ℝ),
      ‖Dpp - thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x +
          planeWaveFun k d₃ x) ω‖ ≤ δ →
      ‖Dpm - thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x -
          planeWaveFun k d₃ x) ω‖ ≤ δ →
      ‖Dmp - thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x +
          planeWaveFun k d₃ x) ω‖ ≤ δ →
      ‖Dmm - thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x -
          planeWaveFun k d₃ x) ω‖ ≤ δ →
      ‖thgEstimator Dpp Dpm Dmp Dmm -
          𝓕 (X.indicator (χ : L2R 3)) (triFreqTransfer k ω d₁ d₂ d₃)‖ ≤ δ / 6) ∧
    (∀ χ' : SupportedL2 X hX,
      (∀ k : ℝ, 0 < k → ∀ ω d₁ d₂ d₃ : R3, ‖ω‖ = 1 → ‖d₁‖ = 1 → ‖d₂‖ = 1 → ‖d₃‖ = 1 →
        ∀ ε η : ℂ, (ε = 1 ∨ ε = -1) → (η = 1 ∨ η = -1) →
        thgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + ε * planeWaveFun k d₂ x +
            η * planeWaveFun k d₃ x) ω =
          thgData k X (χ' : L2R 3) (fun x => planeWaveFun k d₁ x + ε * planeWaveFun k d₂ x +
            η * planeWaveFun k d₃ x) ω) →
      χ = χ') := by
  have hχ := integrableOn_of_supportedL2 hXsub χ
  refine ⟨fun k u φ => thgField_distributional k hR hXsub χ u φ,
    fun k u ω hω => tendsto_thgField_farField k hR hXsub χ u hω, fun k ω d₁ d₂ d₃ => ?_,
    fun k hk => triFreqCoverage_eq_closedBall hk, fun k hk d => thgEwaldSlice_eq_sphere hk d,
    fun k ω d₁ d₂ d₃ _ _ _ _ _ hpp hpm hmp hmm =>
      norm_thgEstimator_sub_fourier_le k hX hχ ω d₁ d₂ d₃ hpp hpm hmp hmm,
    fun χ' h => eq_of_thgData_eq hXsub χ χ' h⟩
  rw [← thgMixed_eq_polarization k ω hχ (boundedOn_planeWave X k d₁)
    (boundedOn_planeWave X k d₂) (boundedOn_planeWave X k d₃),
    thgMixed_planeWave_eq_fourier k hX]

end MathlibExt.Analysis.Scattering.ThirdHarmonicCubicOpticalTomography3D
