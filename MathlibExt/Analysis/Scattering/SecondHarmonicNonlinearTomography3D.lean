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
# Second-Harmonic Generation (SHG) Quadratic Nonlinear Tomography in `ℝ³`

Track N, rung N2. A fundamental field `u` of frequency `k` in a medium with a quadratic
susceptibility `χ` supported in a bounded scatterer `X ⊆ ℝ³` radiates a second-harmonic field
`v` of frequency `2k` solving
`Δ v + (2k)² v = -(2k)² χ u²`
(we write the source as `(2k)² χ u²`, so the brief's `χ⁽²⁾` is `(2k)² χ`; undepleted pump: the
harmonic does not feed back into `u`). We prove:

1. **SHG field and data.** `shgField k χ u` is the outgoing volume potential of `χ u²` at
   frequency `2k`; it solves the whole-space distributional SHG equation
   (`shgField_distributional`), the classical homogeneous Helmholtz equation outside the scatterer
   (`shgField_exterior`), and its far-field limit is `((2k)² / (4π)) · shgData k X χ u ω`
   (`tendsto_shgField_farField`), where
   `shgData k X χ u ω = ∫_X e^{-2ik⟨x,ω⟩} χ(x) u(x)² dx`.
2. **Higher-order linearization (two-wave interaction).** For a superposed fundamental field
   `ε₁ a + ε₂ b` the data is *exactly* the quadratic form
   `ε₁² B(a,a) + 2 ε₁ ε₂ B(a,b) + ε₂² B(b,b)` (`shgData_two_wave`); the mixed second derivative
   `∂²/∂ε₁∂ε₂` at `0` is `2 B(a,b)` (`shgData_mixed_deriv`), and the finite polarization
   `B(a,b) = (D(a+b) - D(a-b)) / 4` isolates it algebraically (`shgMixed_eq_polarization`).
   Total linear Lippmann–Schwinger fields superpose (`lippmannSchwinger_superposition`,
   `lippmannSchwinger_superposition_unique`), so this applies to the physical fundamental fields.
3. **Sum-frequency Fourier data.** For incident plane waves of directions `d₁, d₂` the
   interaction term is the Fourier transform of `1_X χ` at the sum-frequency transfer
   `(k / 2π)(2ω - d₁ - d₂)` (`shgMixed_planeWave_eq_fourier`), and these transfers over unit
   `ω, d₁, d₂` fill exactly the closed ball of radius `2k/π` (`sumFreqCoverage_eq_closedBall`).
   With a linear background (`u = plane wave + s`, `‖s‖ ≤ σ` on `X`) the interaction term equals
   the Fourier datum up to the explicit floor `(σ₁ + σ₂ + σ₁σ₂) ‖χ‖_{L¹(X)}`
   (`norm_shgMixed_totalField_sub_fourier_le`).
4. **Stability.** Forward Lipschitz bound in `χ` (`norm_shgMixed_sub_le`); Lipschitz
   stability of the Fourier data map with constant `1/4` per polarization datum
   (`norm_fourier_sub_le_polarization`); noisy reconstruction error `δ / 2`
   (`norm_shgEstimator_sub_fourier_le`, with background floor in
   `norm_shgEstimator_totalField_sub_fourier_le`).
5. **Uniqueness.** Multi-frequency plane-wave SHG data determine `𝓕(1_X χ)` everywhere
   (`fourier_indicator_eq_of_shgData_eq`) and hence `χ ∈ L²_X` itself
   (`eq_of_shgData_eq`).

Not attacked: single-frequency uniqueness (needs analytic continuation of `𝓕(1_X χ)` off the
ball), stability of `χ` itself in a norm (only the Fourier data map is Lipschitz), pump
depletion / back-coupling of `v` into `u`, the full Kurylev–Lassas–Uhlmann source-to-solution
theory, and existence of the total fundamental field (taken as an input).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology Laplacian
open scoped RealInnerProductSpace SchwartzMap ENNReal

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: SHG data and the exact two-wave quadratic structure -/

section TwoWave

/-- **SHG far-field data** `D_k[χ, u](ω) = ∫_X e^{-2ik⟨x,ω⟩} χ(x) u(x)² dx`. -/
def shgData (k : ℝ) (X : Set R3) (χ u : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ x in X, planeWaveFun (-(2 * k)) ω x * (χ x * u x ^ 2)

/-- **Two-wave interaction form** `B_k[χ](a, b)(ω) = ∫_X e^{-2ik⟨x,ω⟩} χ(x) a(x) b(x) dx`. -/
def shgMixed (k : ℝ) (X : Set R3) (χ a b : R3 → ℂ) (ω : R3) : ℂ :=
  ∫ x in X, planeWaveFun (-(2 * k)) ω x * (χ x * (a x * b x))

/-- A field `a` is a.e.-bounded by `M` and measurable on `X`. -/
def BoundedOn (X : Set R3) (a : R3 → ℂ) (M : ℝ) : Prop :=
  AEStronglyMeasurable a ((volume : Measure R3).restrict X) ∧
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖a x‖ ≤ M

theorem boundedOn_planeWave (X : Set R3) (k : ℝ) (d : R3) :
    BoundedOn X (planeWaveFun k d) 1 :=
  ⟨(continuous_planeWaveFun k d).aestronglyMeasurable,
    Eventually.of_forall fun x => (norm_planeWaveFun k d x).le⟩

theorem BoundedOn.add {X : Set R3} {a b : R3 → ℂ} {Ma Mb : ℝ} (ha : BoundedOn X a Ma)
    (hb : BoundedOn X b Mb) : BoundedOn X (a + b) (Ma + Mb) := by
  refine ⟨ha.1.add hb.1, ?_⟩
  filter_upwards [ha.2, hb.2] with x hax hbx
  exact (norm_add_le _ _).trans (add_le_add hax hbx)

theorem integrable_shgMixed_integrand (k : ℝ) {X : Set R3} {χ a b : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb) :
    Integrable (fun x => planeWaveFun (-(2 * k)) ω x * (χ x * (a x * b x)))
      ((volume : Measure R3).restrict X) := by
  have hf : AEStronglyMeasurable (fun x => planeWaveFun (-(2 * k)) ω x * (a x * b x))
      ((volume : Measure R3).restrict X) :=
    (continuous_planeWaveFun _ ω).aestronglyMeasurable.mul (ha.1.mul hb.1)
  have hbd : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖planeWaveFun (-(2 * k)) ω x * (a x * b x)‖ ≤ Ma * Mb := by
    filter_upwards [ha.2, hb.2] with x hax hbx
    rw [norm_mul, norm_planeWaveFun, one_mul, norm_mul]
    exact mul_le_mul hax hbx (norm_nonneg _) ((norm_nonneg _).trans hax)
  refine (Integrable.bdd_mul hχ hf hbd).congr (Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- **Exact two-wave quadratic structure:** the SHG data of a superposed fundamental field
`ε₁ a + ε₂ b` is the quadratic form `ε₁² B(a,a) + 2 ε₁ ε₂ B(a,b) + ε₂² B(b,b)`. -/
theorem shgData_two_wave (k : ℝ) {X : Set R3} {χ a b : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb)
    (ε₁ ε₂ : ℂ) :
    shgData k X χ (fun x => ε₁ * a x + ε₂ * b x) ω =
      ε₁ ^ 2 * shgMixed k X χ a a ω + 2 * ε₁ * ε₂ * shgMixed k X χ a b ω +
        ε₂ ^ 2 * shgMixed k X χ b b ω := by
  have h1 := (integrable_shgMixed_integrand k ω hχ ha ha).const_mul (ε₁ ^ 2)
  have h2 := (integrable_shgMixed_integrand k ω hχ ha hb).const_mul (2 * ε₁ * ε₂)
  have h3 := (integrable_shgMixed_integrand k ω hχ hb hb).const_mul (ε₂ ^ 2)
  unfold shgData shgMixed
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2,
    ← integral_add ?_ h3]
  swap
  · exact Integrable.add h1 h2
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  ring

/-- **Higher-order linearization:** the mixed second derivative `∂²/∂ε₂∂ε₁` of the SHG data at
`ε = 0` is twice the two-wave interaction form. -/
theorem shgData_mixed_deriv (k : ℝ) {X : Set R3} {χ a b : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb) :
    deriv (fun t : ℂ =>
        deriv (fun s : ℂ => shgData k X χ (fun x => s * a x + t * b x) ω) 0) 0 =
      2 * shgMixed k X χ a b ω := by
  set A := shgMixed k X χ a a ω
  set B := shgMixed k X χ a b ω
  set C := shgMixed k X χ b b ω
  have hexp : ∀ s t : ℂ, shgData k X χ (fun x => s * a x + t * b x) ω =
      s ^ 2 * A + 2 * s * t * B + t ^ 2 * C := fun s t => shgData_two_wave k ω hχ ha hb s t
  simp_rw [hexp]
  have hin : ∀ t : ℂ, deriv (fun s : ℂ => s ^ 2 * A + 2 * s * t * B + t ^ 2 * C) 0 =
      2 * t * B := by
    intro t
    have h : HasDerivAt (fun s : ℂ => s ^ 2 * A + 2 * s * t * B + t ^ 2 * C)
        ((2 : ℕ) * (0 : ℂ) ^ (2 - 1) * A + 2 * 1 * t * B) 0 :=
      (HasDerivAt.add ((hasDerivAt_pow 2 (0 : ℂ)).mul_const A)
        ((((hasDerivAt_id (0 : ℂ)).const_mul 2).mul_const t).mul_const B)).add_const _
    rw [h.deriv]
    ring
  simp_rw [hin]
  have h : HasDerivAt (fun t : ℂ => 2 * t * B) (2 * 1 * B) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_mul 2).mul_const B
  rw [h.deriv]
  ring

/-- **Algebraic isolation by polarization:** `B(a,b) = (D(a+b) - D(a-b)) / 4`; the
self-interaction terms `B(a,a)`, `B(b,b)` cancel exactly. -/
theorem shgMixed_eq_polarization (k : ℝ) {X : Set R3} {χ a b : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) {Ma Mb : ℝ} (ha : BoundedOn X a Ma) (hb : BoundedOn X b Mb) :
    shgMixed k X χ a b ω =
      (shgData k X χ (fun x => a x + b x) ω - shgData k X χ (fun x => a x - b x) ω) / 4 := by
  have hp := shgData_two_wave k ω hχ ha hb 1 1
  have hm := shgData_two_wave k ω hχ ha hb 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hp hm
  rw [hp, hm]
  ring

/-- **Superposition of linear fundamental fields:** solutions of `u = f + K u` superpose. -/
theorem lippmannSchwinger_superposition {E : Type*} [AddCommGroup E] [Module ℂ E]
    (K : E →ₗ[ℂ] E) {f₁ f₂ u₁ u₂ : E} (h₁ : u₁ = f₁ + K u₁) (h₂ : u₂ = f₂ + K u₂) (ε₁ ε₂ : ℂ) :
    ε₁ • u₁ + ε₂ • u₂ = (ε₁ • f₁ + ε₂ • f₂) + K (ε₁ • u₁ + ε₂ • u₂) := by
  rw [map_add, map_smul, map_smul]
  conv_lhs => rw [h₁, h₂]
  simp only [smul_add]
  abel

/-- If `u = f + K u` has unique solutions, the total field of a two-wave incident field is the
superposition of the single-wave total fields. -/
theorem lippmannSchwinger_superposition_unique {E : Type*} [AddCommGroup E] [Module ℂ E]
    (K : E →ₗ[ℂ] E) (hinj : ∀ v : E, v = K v → v = 0) {f₁ f₂ u₁ u₂ u : E}
    (h₁ : u₁ = f₁ + K u₁) (h₂ : u₂ = f₂ + K u₂) (ε₁ ε₂ : ℂ)
    (hu : u = (ε₁ • f₁ + ε₂ • f₂) + K u) :
    u = ε₁ • u₁ + ε₂ • u₂ := by
  have hs := lippmannSchwinger_superposition K h₁ h₂ ε₁ ε₂
  have h0 : u - (ε₁ • u₁ + ε₂ • u₂) = K (u - (ε₁ • u₁ + ε₂ • u₂)) := by
    rw [map_sub]
    conv_lhs => rw [hu, hs]
    abel
  exact sub_eq_zero.mp (hinj _ h0)

end TwoWave

/-! ### Section 2: Sum-frequency Fourier data and its coverage -/

section SumFrequency

/-- Sum-frequency momentum transfer `(k / 2π) (2ω - d₁ - d₂)`. -/
def sumFreqTransfer (k : ℝ) (ω d₁ d₂ : R3) : R3 :=
  (k / (2 * Real.pi)) • ((2 : ℝ) • ω - d₁ - d₂)

/-- **Sum-frequency Fourier identity:** for incident plane waves `e^{ik⟨x,d₁⟩}`,
`e^{ik⟨x,d₂⟩}` the two-wave interaction form is `𝓕(1_X χ)` at the sum-frequency transfer. -/
theorem shgMixed_planeWave_eq_fourier (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (χ : R3 → ℂ) (ω d₁ d₂ : R3) :
    shgMixed k X χ (planeWaveFun k d₁) (planeWaveFun k d₂) ω =
      𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂) := by
  unfold shgMixed
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [Set.indicator_of_mem hx, planeWaveFun, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, sumFreqTransfer, real_inner_smul_right, inner_sub_right]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    calc Complex.exp (Complex.I * ((-(2 * k) : ℝ) : ℂ) * (⟪x, ω⟫ : ℂ)) *
          (χ x * (Complex.exp (Complex.I * (k : ℂ) * (⟪x, d₁⟫ : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (⟪x, d₂⟫ : ℂ))))
        = Complex.exp (Complex.I * ((-(2 * k) : ℝ) : ℂ) * (⟪x, ω⟫ : ℂ) +
            Complex.I * (k : ℂ) * (⟪x, d₁⟫ : ℂ) + Complex.I * (k : ℂ) * (⟪x, d₂⟫ : ℂ)) *
            χ x := by
          rw [Complex.exp_add, Complex.exp_add]; ring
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

theorem norm_sumFreqTransfer_le {k : ℝ} (hk : 0 < k) {ω d₁ d₂ : R3} (hω : ‖ω‖ = 1)
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) :
    ‖sumFreqTransfer k ω d₁ d₂‖ ≤ 2 * k / Real.pi := by
  have h4 : ‖(2 : ℝ) • ω - d₁ - d₂‖ ≤ 4 := by
    calc ‖(2 : ℝ) • ω - d₁ - d₂‖ ≤ ‖(2 : ℝ) • ω - d₁‖ + ‖d₂‖ := norm_sub_le _ _
      _ ≤ ‖(2 : ℝ) • ω‖ + ‖d₁‖ + ‖d₂‖ := by gcongr; exact norm_sub_le _ _
      _ = 4 := by rw [norm_smul, hω, hd₁, hd₂]; norm_num
  have hc : 0 ≤ k / (2 * Real.pi) := by positivity
  rw [sumFreqTransfer, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  calc k / (2 * Real.pi) * ‖(2 : ℝ) • ω - d₁ - d₂‖ ≤ k / (2 * Real.pi) * 4 :=
        mul_le_mul_of_nonneg_left h4 hc
    _ = 2 * k / Real.pi := by field_simp; ring

theorem exists_sumFreqTransfer_eq {k : ℝ} (hk : 0 < k) {ξ : R3}
    (hξ : ‖ξ‖ ≤ 2 * k / Real.pi) :
    ∃ ω d : R3, ‖ω‖ = 1 ∧ ‖d‖ = 1 ∧ sumFreqTransfer k ω d d = ξ := by
  have hpi := Real.pi_pos
  have hw : ‖(Real.pi / k) • ξ‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpi hk)]
    calc Real.pi / k * ‖ξ‖ ≤ Real.pi / k * (2 * k / Real.pi) :=
          mul_le_mul_of_nonneg_left hξ (div_pos hpi hk).le
      _ = 2 := by field_simp
  obtain ⟨ω, d, hω, hd, hωd⟩ := exists_unit_sub_eq hw
  refine ⟨ω, d, hω, hd, ?_⟩
  have h2 : (2 : ℝ) • ω - d - d = (2 : ℝ) • (ω - d) := by module
  rw [sumFreqTransfer, h2, hωd, smul_smul, smul_smul]
  have hc : k / (2 * Real.pi) * 2 * (Real.pi / k) = 1 := by field_simp
  rw [hc, one_smul]

/-- The set of sum-frequency transfers reachable from unit `ω, d₁, d₂`. -/
def sumFreqCoverage (k : ℝ) : Set R3 :=
  {ξ | ∃ ω d₁ d₂ : R3, ‖ω‖ = 1 ∧ ‖d₁‖ = 1 ∧ ‖d₂‖ = 1 ∧ sumFreqTransfer k ω d₁ d₂ = ξ}

/-- **Exact sum-frequency coverage:** the observable Fourier set is the closed ball of radius
`2k/π` (in Mathlib's `e^{-2πi⟨x,ξ⟩}` convention, i.e. wavenumbers up to `4k`). -/
theorem sumFreqCoverage_eq_closedBall {k : ℝ} (hk : 0 < k) :
    sumFreqCoverage k = closedBall (0 : R3) (2 * k / Real.pi) := by
  ext ξ
  simp only [sumFreqCoverage, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨ω, d₁, d₂, hω, hd₁, hd₂, rfl⟩
    exact norm_sumFreqTransfer_le hk hω hd₁ hd₂
  · intro hξ
    obtain ⟨ω, d, hω, hd, h⟩ := exists_sumFreqTransfer_eq hk hξ
    exact ⟨ω, d, d, hω, hd, hd, h⟩

end SumFrequency

/-! ### Section 3: Linear background scattering floor and stability -/

section Stability

/-- **Born floor with a linear background:** if the fundamental fields are plane waves plus
scattered parts bounded by `σ₁, σ₂` on `X`, the interaction form equals the sum-frequency
Fourier datum up to `(σ₁ + σ₂ + σ₁σ₂) ‖χ‖_{L¹(X)}`. -/
theorem norm_shgMixed_totalField_sub_fourier_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ : R3 → ℂ} (hχ : IntegrableOn χ X) (ω d₁ d₂ : R3) {s₁ s₂ : R3 → ℂ} {σ₁ σ₂ : ℝ}
    (hs₁ : BoundedOn X s₁ σ₁) (hs₂ : BoundedOn X s₂ σ₂) :
    ‖shgMixed k X χ (planeWaveFun k d₁ + s₁) (planeWaveFun k d₂ + s₂) ω -
        𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂)‖ ≤
      (σ₁ + σ₂ + σ₁ * σ₂) * ∫ x in X, ‖χ x‖ := by
  rw [← shgMixed_planeWave_eq_fourier k hX]
  have hI1 := integrable_shgMixed_integrand k ω hχ
    ((boundedOn_planeWave X k d₁).add hs₁) ((boundedOn_planeWave X k d₂).add hs₂)
  have hI2 := integrable_shgMixed_integrand k ω hχ
    (boundedOn_planeWave X k d₁) (boundedOn_planeWave X k d₂)
  unfold shgMixed
  rw [← integral_sub hI1 hI2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hχ.norm.const_mul _) ?_
  filter_upwards [hs₁.2, hs₂.2] with x h1 h2
  have hσ₁ : 0 ≤ σ₁ := (norm_nonneg _).trans h1
  have hσ₂ : 0 ≤ σ₂ := (norm_nonneg _).trans h2
  have heq : planeWaveFun (-(2 * k)) ω x * (χ x * ((planeWaveFun k d₁ + s₁) x *
        (planeWaveFun k d₂ + s₂) x)) -
      planeWaveFun (-(2 * k)) ω x * (χ x * (planeWaveFun k d₁ x * planeWaveFun k d₂ x)) =
      planeWaveFun (-(2 * k)) ω x * χ x * (planeWaveFun k d₁ x * s₂ x +
        s₁ x * planeWaveFun k d₂ x + s₁ x * s₂ x) := by
    simp only [Pi.add_apply]; ring
  rw [heq, norm_mul, norm_mul, norm_planeWaveFun, one_mul, mul_comm]
  gcongr
  calc ‖planeWaveFun k d₁ x * s₂ x + s₁ x * planeWaveFun k d₂ x + s₁ x * s₂ x‖
      ≤ ‖planeWaveFun k d₁ x * s₂ x‖ + ‖s₁ x * planeWaveFun k d₂ x‖ + ‖s₁ x * s₂ x‖ :=
        norm_add₃_le
    _ ≤ σ₂ + σ₁ + σ₁ * σ₂ := by
        rw [norm_mul, norm_mul, norm_mul, norm_planeWaveFun, norm_planeWaveFun, one_mul, mul_one]
        gcongr
    _ = σ₁ + σ₂ + σ₁ * σ₂ := by ring

/-- **Forward Lipschitz stability** of the interaction form in the susceptibility. -/
theorem norm_shgMixed_sub_le (k : ℝ) {X : Set R3} {χ χ' a b : R3 → ℂ} (ω : R3)
    (hχ : IntegrableOn χ X) (hχ' : IntegrableOn χ' X) {Ma Mb : ℝ} (ha : BoundedOn X a Ma)
    (hb : BoundedOn X b Mb) :
    ‖shgMixed k X χ a b ω - shgMixed k X χ' a b ω‖ ≤ Ma * Mb * ∫ x in X, ‖χ x - χ' x‖ := by
  unfold shgMixed
  rw [← integral_sub (integrable_shgMixed_integrand k ω hχ ha hb)
    (integrable_shgMixed_integrand k ω hχ' ha hb), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hχ.sub hχ').norm.const_mul _) ?_
  filter_upwards [ha.2, hb.2] with x hax hbx
  have heq : planeWaveFun (-(2 * k)) ω x * (χ x * (a x * b x)) -
      planeWaveFun (-(2 * k)) ω x * (χ' x * (a x * b x)) =
      planeWaveFun (-(2 * k)) ω x * (a x * b x) * (χ x - χ' x) := by ring
  rw [heq, norm_mul, norm_mul, norm_planeWaveFun, one_mul, norm_mul]
  gcongr
  exact (norm_nonneg _).trans hax

/-- **Lipschitz stability of the Fourier data map:** the sum-frequency Fourier datum moves by at
most `1/4` of the change in each of the two polarization data `D(p₁ ± p₂)`. -/
theorem norm_fourier_sub_le_polarization (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ χ' : R3 → ℂ} (hχ : IntegrableOn χ X) (hχ' : IntegrableOn χ' X) (ω d₁ d₂ : R3) :
    ‖𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂) -
        𝓕 (X.indicator χ') (sumFreqTransfer k ω d₁ d₂)‖ ≤
      (‖shgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω -
          shgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω‖ +
        ‖shgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω -
          shgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω‖) / 4 := by
  rw [← shgMixed_planeWave_eq_fourier k hX, ← shgMixed_planeWave_eq_fourier k hX,
    shgMixed_eq_polarization k ω hχ (boundedOn_planeWave X k d₁) (boundedOn_planeWave X k d₂),
    shgMixed_eq_polarization k ω hχ' (boundedOn_planeWave X k d₁) (boundedOn_planeWave X k d₂)]
  set P := shgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω
  set M := shgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω
  set P' := shgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω
  set M' := shgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω
  have h : (P - M) / 4 - (P' - M') / 4 = ((P - P') - (M - M')) / 4 := by ring
  rw [h, norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
  gcongr
  exact norm_sub_le _ _

/-- Polarization estimator from two (noisy) SHG measurements. -/
def shgEstimator (Dplus Dminus : ℂ) : ℂ := (Dplus - Dminus) / 4

/-- **Noisy sum-frequency reconstruction:** from SHG data `D(p₁ ± p₂)` measured to accuracy `δ`,
the polarization estimator recovers `𝓕(1_X χ)` at the sum-frequency transfer to accuracy `δ/2`. -/
theorem norm_shgEstimator_sub_fourier_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ : R3 → ℂ} (hχ : IntegrableOn χ X) (ω d₁ d₂ : R3) {Dplus Dminus : ℂ} {δ : ℝ}
    (hplus : ‖Dplus - shgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω‖ ≤ δ)
    (hminus :
      ‖Dminus - shgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω‖ ≤ δ) :
    ‖shgEstimator Dplus Dminus - 𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂)‖ ≤ δ / 2 := by
  rw [← shgMixed_planeWave_eq_fourier k hX,
    shgMixed_eq_polarization k ω hχ (boundedOn_planeWave X k d₁) (boundedOn_planeWave X k d₂),
    shgEstimator]
  set P := shgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω
  set M := shgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω
  have h : (Dplus - Dminus) / 4 - (P - M) / 4 = ((Dplus - P) - (Dminus - M)) / 4 := by ring
  rw [h, norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
  calc ‖(Dplus - P) - (Dminus - M)‖ / 4 ≤ (‖Dplus - P‖ + ‖Dminus - M‖) / 4 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (δ + δ) / 4 := by gcongr
    _ = δ / 2 := by ring

/-- **Noisy reconstruction with a linear background:** with total fundamental fields
`pᵢ + sᵢ` (`‖sᵢ‖ ≤ σᵢ` on `X`) and SHG data measured to accuracy `δ`, the polarization estimator
recovers `𝓕(1_X χ)` at the sum-frequency transfer to `δ/2 + (σ₁ + σ₂ + σ₁σ₂) ‖χ‖_{L¹(X)}`. -/
theorem norm_shgEstimator_totalField_sub_fourier_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {χ : R3 → ℂ} (hχ : IntegrableOn χ X) (ω d₁ d₂ : R3) {s₁ s₂ : R3 → ℂ} {σ₁ σ₂ : ℝ}
    (hs₁ : BoundedOn X s₁ σ₁) (hs₂ : BoundedOn X s₂ σ₂) {Dplus Dminus : ℂ} {δ : ℝ}
    (hplus : ‖Dplus - shgData k X χ (fun x => (planeWaveFun k d₁ + s₁) x +
        (planeWaveFun k d₂ + s₂) x) ω‖ ≤ δ)
    (hminus : ‖Dminus - shgData k X χ (fun x => (planeWaveFun k d₁ + s₁) x -
        (planeWaveFun k d₂ + s₂) x) ω‖ ≤ δ) :
    ‖shgEstimator Dplus Dminus - 𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂)‖ ≤
      δ / 2 + (σ₁ + σ₂ + σ₁ * σ₂) * ∫ x in X, ‖χ x‖ := by
  have hpol := shgMixed_eq_polarization k ω hχ ((boundedOn_planeWave X k d₁).add hs₁)
    ((boundedOn_planeWave X k d₂).add hs₂)
  have hfloor := norm_shgMixed_totalField_sub_fourier_le k hX hχ ω d₁ d₂ hs₁ hs₂
  set B := shgMixed k X χ (planeWaveFun k d₁ + s₁) (planeWaveFun k d₂ + s₂) ω
  set P := shgData k X χ (fun x => (planeWaveFun k d₁ + s₁) x + (planeWaveFun k d₂ + s₂) x) ω
  set M := shgData k X χ (fun x => (planeWaveFun k d₁ + s₁) x - (planeWaveFun k d₂ + s₂) x) ω
  have hest : ‖shgEstimator Dplus Dminus - B‖ ≤ δ / 2 := by
    rw [hpol, shgEstimator]
    have h : (Dplus - Dminus) / 4 - (P - M) / 4 = ((Dplus - P) - (Dminus - M)) / 4 := by ring
    rw [h, norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
    calc ‖(Dplus - P) - (Dminus - M)‖ / 4 ≤ (‖Dplus - P‖ + ‖Dminus - M‖) / 4 := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (δ + δ) / 4 := by gcongr
      _ = δ / 2 := by ring
  calc ‖shgEstimator Dplus Dminus - 𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂)‖
      ≤ ‖shgEstimator Dplus Dminus - B‖ +
          ‖B - 𝓕 (X.indicator χ) (sumFreqTransfer k ω d₁ d₂)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ / 2 + (σ₁ + σ₂ + σ₁ * σ₂) * ∫ x in X, ‖χ x‖ := add_le_add hest hfloor

end Stability

/-! ### Section 4: Uniqueness from multi-frequency SHG data -/

section Uniqueness

/-- **Fourier uniqueness:** if two susceptibilities give the same plane-wave SHG data
`D(p₁ ± p₂)` for every frequency `k > 0` and unit `ω, d₁, d₂`, then `𝓕(1_X χ) = 𝓕(1_X χ')`. -/
theorem fourier_indicator_eq_of_shgData_eq {X : Set R3} (hX : MeasurableSet X)
    {χ χ' : R3 → ℂ} (hχ : IntegrableOn χ X) (hχ' : IntegrableOn χ' X)
    (h : ∀ k : ℝ, 0 < k → ∀ ω d₁ d₂ : R3, ‖ω‖ = 1 → ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      shgData k X χ (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω =
          shgData k X χ' (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω ∧
        shgData k X χ (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω =
          shgData k X χ' (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω) :
    𝓕 (X.indicator χ) = 𝓕 (X.indicator χ') := by
  funext ξ
  set k : ℝ := Real.pi * ‖ξ‖ / 2 + 1
  have hk : 0 < k := by positivity
  have hξ : ‖ξ‖ ≤ 2 * k / Real.pi := by
    have hpi := Real.pi_pos
    rw [le_div_iff₀ hpi]
    dsimp only [k]
    nlinarith
  obtain ⟨ω, d, hω, hd, hξeq⟩ := exists_sumFreqTransfer_eq hk hξ
  rw [← hξeq]
  have hle := norm_fourier_sub_le_polarization k hX hχ hχ' ω d d
  obtain ⟨hp, hm⟩ := h k hk ω d d hω hd hd
  rw [hp, hm, sub_self, sub_self, norm_zero, add_zero, zero_div] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- A function in `L²_X` with `X` bounded is integrable on `X`. -/
theorem integrableOn_of_supportedL2 {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) :
    IntegrableOn (χ : L2R 3) X := by
  have hXfin : volume X < ⊤ := lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin.ne
  exact ((Lp.memLp (χ : L2R 3)).restrict X).integrable (by norm_num)

theorem indicator_ae_eq_of_supportedL2 {X : Set R3} {hX : MeasurableSet X}
    (χ : SupportedL2 X hX) :
    X.indicator (χ : L2R 3) =ᵐ[volume] (χ : L2R 3) := by
  have h := spatialProj_coeFn X hX (χ : L2R 3)
  rw [spatialProj_apply_of_mem_supportedL2 X hX χ] at h
  exact h.symm

/-- **Uniqueness of the susceptibility:** multi-frequency plane-wave SHG data determine
`χ ∈ L²_X` for every bounded measurable scatterer `X`. -/
theorem eq_of_shgData_eq {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (χ χ' : SupportedL2 X hX)
    (h : ∀ k : ℝ, 0 < k → ∀ ω d₁ d₂ : R3, ‖ω‖ = 1 → ‖d₁‖ = 1 → ‖d₂‖ = 1 →
      shgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω =
          shgData k X (χ' : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω ∧
        shgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω =
          shgData k X (χ' : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω) :
    χ = χ' := by
  have hF := fourier_indicator_eq_of_shgData_eq hX (integrableOn_of_supportedL2 hXsub χ)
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

/-! ### Section 5: The SHG field: PDE, exterior equation and far field -/

section SHGField

/-- Pointwise square `u²` of a bounded fundamental field, as an `L^∞(X)` element. -/
def sqField {X : Set R3} (u : LInfR3 X) : LInfR3 X :=
  ((Lp.memLp u).mul (Lp.memLp u) (r := ∞)).toLp ((u : R3 → ℂ) * u)

theorem sqField_coeFn {X : Set R3} (u : LInfR3 X) :
    (sqField u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => u x ^ 2 := by
  filter_upwards [((Lp.memLp u).mul (Lp.memLp u) (r := ∞)).coeFn_toLp] with x hx
  rw [sqField, hx, Pi.mul_apply, sq]

/-- **Second-harmonic field** `v = (2k)² ∫_X G_{2k}(x - y) χ(y) u(y)² dy`. -/
def shgField (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (χ : SupportedL2 X hX)
    (u : LInfR3 X) : R3 → ℂ :=
  helmholtzVolumeRaw (2 * k) χ (sqField u)

/-- **Whole-space distributional SHG equation** `Δ v + (2k)² v = -(2k)² χ u²`. -/
theorem shgField_distributional (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) (u : LInfR3 X)
    (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, shgField k χ u x * (Δ φ x + ((2 * k : ℝ) : ℂ) ^ 2 * φ x) =
      -(((2 * k : ℝ) : ℂ) ^ 2) * ∫ y in X, ((χ : L2R 3) y * u y ^ 2) * φ y := by
  rw [shgField, helmholtz_volumeRaw_distributional (2 * k) hR hXsub χ (sqField u) φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [sqField_coeFn u] with y hy
  rw [hy]

/-- **Classical exterior equation** `Δ v + (2k)² v = 0` outside the scatterer. -/
theorem shgField_exterior (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3}
    (hx₀ : R < ‖x₀‖) :
    Δ (shgField k χ u) x₀ + ((2 * k : ℝ) : ℂ) ^ 2 * shgField k χ u x₀ = 0 :=
  helmholtz_volumeRaw_exterior (2 * k) hR hXsub χ (sqField u) hx₀

/-- **Far field of the second harmonic:**
`r e^{-2ikr} v(r ω) → ((2k)² / 4π) · shgData k X χ u ω` as `r → ∞`. -/
theorem tendsto_shgField_farField (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) (u : LInfR3 X)
    {ω : R3} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ => (r : ℂ) * Complex.exp (-(Complex.I * ((2 * k : ℝ) : ℂ) * (r : ℂ))) *
        shgField k χ u (r • ω))
      atTop (𝓝 ((((2 * k) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        shgData k X (χ : L2R 3) (fun x => u x) ω)) := by
  have h := tendsto_farFieldAmplitude3D (2 * k) hR hXsub χ (sqField u) hω
  convert h using 2
  · rfl
  · rw [farFieldAmplitude3D, shgData]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [sqField_coeFn u] with y hy
    rw [hy, planeWaveFun]
    congr 2
    push_cast
    ring

end SHGField

/-! ### Section 6: Capstone -/

/-- **SHG quadratic nonlinear tomography capstone.** For a bounded scatterer
`X ⊆ closedBall 0 R` and susceptibility `χ ∈ L²_X`:
(i) the second-harmonic field of any bounded fundamental field solves the distributional SHG
equation and radiates the far field `((2k)²/4π) · shgData`;
(ii) for incident plane waves the two-wave interaction term isolated by polarization is exactly
`𝓕(1_X χ)` at the sum-frequency transfer, and these transfers cover exactly the closed ball of
radius `2k/π`;
(iii) noisy data at accuracy `δ` give that Fourier datum to accuracy `δ/2`;
(iv) multi-frequency plane-wave SHG data determine `χ`. -/
theorem shg_nonlinear_tomography_capstone {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (χ : SupportedL2 X hX) :
    (∀ (k : ℝ) (u : LInfR3 X) (φ : 𝓢(R3, ℂ)),
      ∫ x : R3, shgField k χ u x * (Δ φ x + ((2 * k : ℝ) : ℂ) ^ 2 * φ x) =
        -(((2 * k : ℝ) : ℂ) ^ 2) * ∫ y in X, ((χ : L2R 3) y * u y ^ 2) * φ y) ∧
    (∀ (k : ℝ) (u : LInfR3 X) (ω : R3), ‖ω‖ = 1 →
      Tendsto (fun r : ℝ =>
          (r : ℂ) * Complex.exp (-(Complex.I * ((2 * k : ℝ) : ℂ) * (r : ℂ))) *
            shgField k χ u (r • ω))
        atTop (𝓝 ((((2 * k) ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          shgData k X (χ : L2R 3) (fun x => u x) ω))) ∧
    (∀ (k : ℝ) (ω d₁ d₂ : R3),
      (shgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω -
          shgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω) / 4 =
        𝓕 (X.indicator (χ : L2R 3)) (sumFreqTransfer k ω d₁ d₂)) ∧
    (∀ k : ℝ, 0 < k → sumFreqCoverage k = closedBall (0 : R3) (2 * k / Real.pi)) ∧
    (∀ (k : ℝ) (ω d₁ d₂ : R3) (Dplus Dminus : ℂ) (δ : ℝ),
      ‖Dplus - shgData k X (χ : L2R 3)
          (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω‖ ≤ δ →
      ‖Dminus - shgData k X (χ : L2R 3)
          (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω‖ ≤ δ →
      ‖shgEstimator Dplus Dminus - 𝓕 (X.indicator (χ : L2R 3)) (sumFreqTransfer k ω d₁ d₂)‖ ≤
        δ / 2) ∧
    (∀ χ' : SupportedL2 X hX,
      (∀ k : ℝ, 0 < k → ∀ ω d₁ d₂ : R3, ‖ω‖ = 1 → ‖d₁‖ = 1 → ‖d₂‖ = 1 →
        shgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω =
            shgData k X (χ' : L2R 3) (fun x => planeWaveFun k d₁ x + planeWaveFun k d₂ x) ω ∧
          shgData k X (χ : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω =
            shgData k X (χ' : L2R 3) (fun x => planeWaveFun k d₁ x - planeWaveFun k d₂ x) ω) →
      χ = χ') := by
  have hχ := integrableOn_of_supportedL2 hXsub χ
  refine ⟨fun k u φ => shgField_distributional k hR hXsub χ u φ,
    fun k u ω hω => tendsto_shgField_farField k hR hXsub χ u hω, fun k ω d₁ d₂ => ?_,
    fun k hk => sumFreqCoverage_eq_closedBall hk,
    fun k ω d₁ d₂ _ _ _ hp hm => norm_shgEstimator_sub_fourier_le k hX hχ ω d₁ d₂ hp hm,
    fun χ' h => eq_of_shgData_eq hXsub χ χ' h⟩
  rw [← shgMixed_eq_polarization k ω hχ (boundedOn_planeWave X k d₁)
    (boundedOn_planeWave X k d₂), shgMixed_planeWave_eq_fourier k hX]

end MathlibExt.Analysis.Scattering.SecondHarmonicNonlinearTomography3D
