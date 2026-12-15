/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Multi-Frequency (Broadband) & Dispersive Multi-Species 3D Helmholtz Tomography

Track C, rung C1 toward the closed-form solution of nonlinear diffraction tomography. Builds on
`HelmholtzVolumeScattering`, `MultiAngleFarFieldTomography` and `DoublyTruncatedNoisyTomography`.

Throughout, a frequency mask `Y` is the **unobserved** (missing) set of frequencies, as on main
(`helmholtzMaskedMeasBilin` observes `Yᶜ`). So the broadband missing mask of a band of
illuminations is the intersection `jointMask Y = ⋂ j, Y j`.

1. **Finite frequency band (`IsFrequencyBand`):** `0 < k_min ≤ k_max` and
   `k_min ≤ k j ≤ k_max` for every illumination `j`. Then `k j ^ 2 ≤ k_max ^ 2` and
   `maxWavenumber k ≤ k_max`.
2. **Broadband mask monotonicity (`norm_spatial_spectral_le_of_subset`,
   `norm_spatial_spectral_jointMask_le`, `norm_spatial_spectral_jointMask_le_min`):**
   `‖P_X P_{⋂ j, Y j}‖ ≤ min_j ‖P_X P_{Y j}‖`. Missing less never hurts.
3. **Broadband closed-form recovery (`broadband_helmholtz3D_closedForm`,
   `broadband_helmholtz3D_doublyTruncated_noisy`):** if a SINGLE frequency `j₀` of the band has
   `‖P_X P_{Y j₀}‖ ≤ α < 1`, the fused broadband Papoulis–Gerchberg + Inverse Born Series recovers
   every contrast below the explicit `k_max` threshold (PDE, far field, Sommerfeld, `HasSum`), and
   the doubly-truncated finite algorithm is `O(δ)`-accurate on noisy broadband data.
4. **Dispersive multi-species unmixing (`dispersiveMix`, `dispersiveUnmix`,
   `dispersiveUnmix_dispersiveMix`, `norm_dispersiveUnmix_noisy_sub_le`):** frequency-dependent
   contrasts `η(·, k_j) = ∑_m A_{jm} η_m` with a left-invertible mixing matrix (`B * A = 1`; for
   square `A`, `IsUnit A.det` and `B = A⁻¹`) are unmixed exactly, and with `O(δ)` error
   `(∑_j ‖B_{mj}‖) δ` from `δ`-noisy per-frequency contrasts.
5. **Concrete dispersive 3D Helmholtz joint recovery (`dispersive_helmholtz3D_jointRecovery`,
   `dispersive_helmholtz3D_noisy_jointRecovery`):** each frequency `j` sees its own contrast
   `η(·, k_j)` through its own single-view 3D Helmholtz system; per-frequency closed-form
   recovery followed by unmixing recovers ALL species exactly (`HasSum`), and the doubly-truncated
   finite algorithm recovers all species at the optimal `O(δ)` rate from noisy data.
6. **Constructive two-frequency / two-species witness
   (`exists_nonvacuous_twoFrequency_twoSpecies_recovery`):** frequencies `k = (1, 2)`, mixing
   `A = [[1, 1], [1, -1]]`, a positive-volume scatterer and a positive-volume super-Ewald missing
   mask outside both Ewald spheres, and two distinct nonzero species fields whose two frequency
   contrasts differ, both recovered identically.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-! ### Section 1: Finite frequency bands -/

section FrequencyBand

/-- **Finite frequency band:** `0 < k_min ≤ k_max` and every wavenumber `k j` lies in
`[k_min, k_max]`. -/
def IsFrequencyBand {ι : Type*} (k : ι → ℝ) (kmin kmax : ℝ) : Prop :=
  0 < kmin ∧ kmin ≤ kmax ∧ ∀ j, kmin ≤ k j ∧ k j ≤ kmax

theorem IsFrequencyBand.kmax_pos {ι : Type*} {k : ι → ℝ} {kmin kmax : ℝ}
    (hb : IsFrequencyBand k kmin kmax) : 0 < kmax :=
  hb.1.trans_le hb.2.1

theorem IsFrequencyBand.sq_le {ι : Type*} {k : ι → ℝ} {kmin kmax : ℝ}
    (hb : IsFrequencyBand k kmin kmax) (j : ι) : k j ^ 2 ≤ kmax ^ 2 :=
  pow_le_pow_left₀ (hb.1.le.trans (hb.2.2 j).1) (hb.2.2 j).2 2

theorem IsFrequencyBand.maxWavenumber_le {ι : Type*} [Fintype ι] {k : ι → ℝ} {kmin kmax : ℝ}
    (hb : IsFrequencyBand k kmin kmax) : maxWavenumber k ≤ kmax := by
  have hkmax : 0 ≤ kmax := hb.kmax_pos.le
  have hsup : (Finset.univ.sup fun j : ι => ‖k j‖₊) ≤ kmax.toNNReal :=
    Finset.sup_le fun j _ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hkmax, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (hb.1.le.trans (hb.2.2 j).1)]
      exact (hb.2.2 j).2
  calc maxWavenumber k ≤ (kmax.toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = kmax := Real.coe_toNNReal _ hkmax

theorem IsFrequencyBand.maxWavenumber_sq_le {ι : Type*} [Fintype ι] {k : ι → ℝ}
    {kmin kmax : ℝ} (hb : IsFrequencyBand k kmin kmax) : maxWavenumber k ^ 2 ≤ kmax ^ 2 :=
  pow_le_pow_left₀ (maxWavenumber_nonneg k) hb.maxWavenumber_le 2

end FrequencyBand

/-! ### Section 2: Broadband missing-mask monotonicity -/

section BroadbandMask

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

theorem spectralProj_congr {A B : Set ℝᵈ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A = B) : spectralProj A hA = spectralProj B hB := by
  subst h
  rfl

theorem spectralProj_comp_of_superset {A B : Set ℝᵈ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (f : L2R d) :
    spectralProj B hB (spectralProj A hA f) = spectralProj A hA f := by
  rw [spectralProj_comp_spectralProj B A hB hA f,
    spectralProj_congr (hB.inter hA) hA (Set.inter_eq_right.mpr hAB)]

/-- **Missing-mask monotonicity:** shrinking the unobserved frequency set can only shrink the
spatial–spectral concentration norm: `A ⊆ B → ‖P_X P_A‖ ≤ ‖P_X P_B‖`. -/
theorem norm_spatial_spectral_le_of_subset (X : Set ℝᵈ) (hX : MeasurableSet X) {A B : Set ℝᵈ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    ‖spatialProj X hX * spectralProj A hA‖ ≤ ‖spatialProj X hX * spectralProj B hB‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  have h : (spatialProj X hX * spectralProj A hA) f =
      (spatialProj X hX * spectralProj B hB) (spectralProj A hA f) := by
    change spatialProj X hX (spectralProj A hA f) =
      spatialProj X hX (spectralProj B hB (spectralProj A hA f))
    rw [spectralProj_comp_of_superset hA hB hAB]
  rw [h]
  exact ((spatialProj X hX * spectralProj B hB).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_spectralProj_apply_le A hA f) (norm_nonneg _))

/-- **Broadband mask bound, per frequency:** the broadband missing mask `⋂ j, Y j` satisfies
`‖P_X P_{⋂ j, Y j}‖ ≤ ‖P_X P_{Y j}‖` for every frequency `j`. -/
theorem norm_spatial_spectral_jointMask_le {ι : Type*} [Countable ι] (X : Set ℝᵈ)
    (hX : MeasurableSet X) (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j)) (j : ι) :
    ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤
      ‖spatialProj X hX * spectralProj (Y j) (hY j)‖ :=
  norm_spatial_spectral_le_of_subset X hX _ _ fun _ hx => Set.mem_iInter.mp hx j

/-- **Broadband mask bound:** `‖P_X P_{Y_broad}‖ ≤ min_j ‖P_X P_{Y j}‖` with
`Y_broad = ⋂ j, Y j`. -/
theorem norm_spatial_spectral_jointMask_le_min {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : Set ℝᵈ) (hX : MeasurableSet X) (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j)) :
    ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun j => ‖spatialProj X hX * spectralProj (Y j) (hY j)‖) :=
  Finset.le_inf' _ _ fun j _ => norm_spatial_spectral_jointMask_le X hX Y hY j

end BroadbandMask

/-! ### Section 3: Broadband closed-form and noisy recovery -/

section BroadbandRecovery

/-- **Broadband 3D Helmholtz Closed-Form Recovery from a Single Contracting Frequency:**
For a finite band `k_min ≤ k j ≤ k_max` of illuminations with missing masks `Y j`, if ONE
frequency `j₀` already has `‖P_X P_{Y j₀}‖ ≤ α < 1`, then the broadband mask contracts with the
same `α`, and the fused broadband Papoulis–Gerchberg left inverse recovers every contrast below the
explicit `k_max` threshold: Lippmann–Schwinger PDE, far-field limit and Sommerfeld radiation at
every frequency, and `HasSum` of the closed-form Inverse Born Series. -/
theorem broadband_helmholtz3D_closedForm {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    {kmin kmax : ℝ} (hband : IsFrequencyBand k kmin kmax) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ} (j₀ : ι)
    (hnorm : ‖spatialProj X hX * spectralProj (Y j₀) (hY j₀)‖ ≤ α) (hα : α < 1) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α ∧
    ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ‖K_multi‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ ∧
      (∀ η : SupportedL2 X hX, K_multi (S.firstBorn η) = η) ∧
      (∀ η : SupportedL2 X hX,
        kmax ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
          sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 →
        (∀ j : ι,
          ((S.totalField η j : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
            fun x => planeWaveFun (k j) (θ j) x +
              helmholtzVolumeRaw (k j) η (S.totalField η j) x)) ∧
        (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
          Tendsto (fun r : ℝ =>
              (r : ℂ) * Complex.exp (-(Complex.I * (k j : ℂ) * (r : ℂ))) *
                helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω))
            atTop (𝓝 (farFieldAmplitude3D (k j) η (S.totalField η j) ω))) ∧
        (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
          Tendsto (fun r : ℝ =>
              (r : ℂ) *
                (deriv (fun t : ℝ => helmholtzVolumeRaw (k j) η (S.totalField η j) (t • ω)) r -
                  Complex.I * (k j : ℂ) *
                    helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω)))
            atTop (𝓝 0)) ∧
        HasSum (S.invBornTerm K_multi (S.forwardMap η)) η) := by
  dsimp only
  have hJ := (norm_spatial_spectral_jointMask_le X hX Y hY j₀).trans hnorm
  obtain ⟨K, hK, hleft, hrec⟩ :=
    multiAngle_helmholtz3D_closedForm_of_jointContraction k θ hX Y hY hR hXsub hJ hα
  refine ⟨hJ, K, hK, hleft, fun η hη => hrec η (lt_of_le_of_lt ?_ hη)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hband.maxWavenumber_sq_le (Real.sqrt_nonneg _)) (norm_nonneg η)

/-- **Broadband Doubly-Truncated Noisy Optimal-Rate Recovery from a Single Contracting
Frequency:** under the same band and single-frequency contraction, every contrast below the
`k_max` threshold `k_max² √(R/(2π)) ‖η‖ < (ρ/4) sharpDataRadius (√|ι| (1-α)⁻¹)` is recovered by
the purely finite logarithmic-depth broadband algorithm at the optimal linear rate `C δ`. -/
theorem broadband_helmholtz3D_doublyTruncated_noisy {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {kmin kmax : ℝ} (hband : IsFrequencyBand k kmin kmax) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ} (j₀ : ι)
    (hnorm : ‖spatialProj X hX * spectralProj (Y j₀) (hY j₀)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : kmax ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹)) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ := by
  have hJ := (norm_spatial_spectral_jointMask_le X hX Y hY j₀).trans hnorm
  refine multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX Y hY hR hXsub hJ
    hα0 hα1 hρ0 hρ1 (lt_of_le_of_lt ?_ hη)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hband.maxWavenumber_sq_le (Real.sqrt_nonneg _)) (norm_nonneg η)

end BroadbandRecovery

/-! ### Section 4: Dispersive multi-species unmixing -/

section DispersiveUnmixing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- **Dispersive mixing:** the contrast seen at frequency `j` is `η(·, k_j) = ∑_m A_{jm} η_m`. -/
def dispersiveMix (A : Matrix ι σ ℂ) (η : σ → E) : ι → E :=
  fun j => ∑ m, A j m • η m

/-- **Unmixing:** `(B ζ)_m = ∑_j B_{mj} ζ_j`. -/
def dispersiveUnmix (B : Matrix σ ι ℂ) (ζ : ι → E) : σ → E :=
  fun m => ∑ j, B m j • ζ j

/-- **Exact unmixing:** a left inverse `B * A = 1` of the mixing matrix recovers every species. -/
theorem dispersiveUnmix_dispersiveMix [DecidableEq σ] {A : Matrix ι σ ℂ} {B : Matrix σ ι ℂ}
    (hBA : B * A = 1) (η : σ → E) : dispersiveUnmix B (dispersiveMix A η) = η := by
  funext m
  simp only [dispersiveUnmix, dispersiveMix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hcoef : ∀ m', (∑ j, B m j * A j m') = (1 : Matrix σ σ ℂ) m m' := fun m' => by
    rw [← hBA, Matrix.mul_apply]
  simp_rw [hcoef, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

/-- **Square case:** an invertible square mixing matrix is unmixed by `A⁻¹`. -/
theorem dispersiveUnmix_inv_dispersiveMix [DecidableEq σ] (A : Matrix σ σ ℂ)
    (hA : IsUnit A.det) (η : σ → E) : dispersiveUnmix A⁻¹ (dispersiveMix A η) = η :=
  dispersiveUnmix_dispersiveMix (Matrix.nonsing_inv_mul A hA) η

/-- Species are uniquely determined by their dispersive contrasts. -/
theorem dispersiveMix_injective [DecidableEq σ] {A : Matrix ι σ ℂ} {B : Matrix σ ι ℂ}
    (hBA : B * A = 1) : Function.Injective (dispersiveMix (E := E) A) := fun η η' h => by
  rw [← dispersiveUnmix_dispersiveMix hBA η, h, dispersiveUnmix_dispersiveMix hBA η']

omit [Fintype σ] in
theorem dispersiveUnmix_sub (B : Matrix σ ι ℂ) (ζ ζ' : ι → E) (m : σ) :
    dispersiveUnmix B ζ' m - dispersiveUnmix B ζ m = ∑ j, B m j • (ζ' j - ζ j) := by
  simp only [dispersiveUnmix, smul_sub, Finset.sum_sub_distrib]

omit [Fintype σ] in
/-- **Linear stability of unmixing:** `‖(B ζ')_m - (B ζ)_m‖ ≤ (∑_j ‖B_{mj}‖) δ`. -/
theorem norm_dispersiveUnmix_sub_le (B : Matrix σ ι ℂ) (ζ ζ' : ι → E) {δ : ℝ}
    (h : ∀ j, ‖ζ' j - ζ j‖ ≤ δ) (m : σ) :
    ‖dispersiveUnmix B ζ' m - dispersiveUnmix B ζ m‖ ≤ (∑ j, ‖B m j‖) * δ := by
  rw [dispersiveUnmix_sub, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

/-- **Noisy `O(δ)` unmixing:** from `δ`-accurate per-frequency contrasts, every species is
recovered to within `(∑_j ‖B_{mj}‖) δ`. -/
theorem norm_dispersiveUnmix_noisy_sub_le [DecidableEq σ] {A : Matrix ι σ ℂ}
    {B : Matrix σ ι ℂ} (hBA : B * A = 1) (η : σ → E) (ζ' : ι → E) {δ : ℝ}
    (h : ∀ j, ‖ζ' j - dispersiveMix A η j‖ ≤ δ) (m : σ) :
    ‖dispersiveUnmix B ζ' m - η m‖ ≤ (∑ j, ‖B m j‖) * δ := by
  have hle := norm_dispersiveUnmix_sub_le B (dispersiveMix A η) ζ' h m
  rwa [dispersiveUnmix_dispersiveMix hBA] at hle

end DispersiveUnmixing

/-! ### Section 5: Concrete dispersive 3D Helmholtz joint recovery -/

section DispersiveHelmholtz3D

/-- **Exact Joint Recovery of All Dispersive Species from Multi-Frequency 3D Helmholtz Data:**
Frequency `j` illuminates the frequency-dependent contrast `η(·, k_j) = ∑_m A_{jm} η_m` through
its own single-view 3D outgoing Helmholtz system with missing mask `Y j`. If every frequency has
`‖P_X P_{Y j}‖ ≤ α < 1`, the band is `k_min ≤ k j ≤ k_max`, `B * A = 1`, and every frequency
contrast is below the explicit `k_max` threshold, then each total field solves its literal
Lippmann–Schwinger equation and the unmixed per-frequency closed-form Inverse Born Series
`∑_n ∑_j B_{mj} η^{(j)}_n` converges to every species `η_m`. -/
theorem dispersive_helmholtz3D_jointRecovery {ι σ : Type*} [Fintype ι] [Fintype σ]
    [DecidableEq σ] (k : ι → ℝ) (θ : ι → R3) {kmin kmax : ℝ}
    (hband : IsFrequencyBand k kmin kmax) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ∀ j, ‖spatialProj X hX * spectralProj (Y j) (hY j)‖ ≤ α) (hα : α < 1)
    {A : Matrix ι σ ℂ} {B : Matrix σ ι ℂ} (hBA : B * A = 1) :
    let S := fun j : ι => helmholtz3DSystem (k j) (θ j) hX (hY j) hR hXsub
    ∃ K : ι → (L2R 3 →L[ℂ] SupportedL2 X hX),
      (∀ j, ‖K j‖ ≤ (1 - α)⁻¹) ∧
      (∀ (j : ι) (ζ : SupportedL2 X hX), K j ((S j).firstBorn ζ) = ζ) ∧
      ∀ η : σ → SupportedL2 X hX,
        (∀ j, kmax ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖dispersiveMix A η j‖ <
          sharpDataRadius ((1 - α)⁻¹) / 2) →
        (∀ j : ι,
          (((S j).totalField (dispersiveMix A η j) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
            fun x => planeWaveFun (k j) (θ j) x +
              ((k j ^ 2 : ℝ) : ℂ) *
                ∫ y in X, helmholtzGreen3D (k j) (x - y) *
                  (((dispersiveMix A η j : SupportedL2 X hX) : L2R 3) y *
                    ((S j).totalField (dispersiveMix A η j)) y))) ∧
        ∀ m : σ, HasSum (fun n => ∑ j, B m j •
            (S j).invBornTerm (K j) ((S j).forwardMap (dispersiveMix A η j)) n) (η m) := by
  dsimp only
  have hj := fun j : ι =>
    helmholtz3D_closedForm_of_contraction (k j) (θ j) hX (hY j) hR hXsub (hnorm j) hα
  dsimp only at hj
  choose K hK hleft hrec using hj
  refine ⟨K, hK, hleft, fun η hη => ?_⟩
  have hη' : ∀ j, k j ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖dispersiveMix A η j‖ <
      sharpDataRadius ((1 - α)⁻¹) / 2 := fun j =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hband.sq_le j) (Real.sqrt_nonneg _)) (norm_nonneg _)) (hη j)
  refine ⟨fun j => (hrec j _ (hη' j)).1, fun m => ?_⟩
  have hsum := hasSum_sum (s := Finset.univ) fun j _ => ((hrec j _ (hη' j)).2).const_smul (B m j)
  have heq : (∑ j, B m j • dispersiveMix A η j) = η m :=
    congrFun (dispersiveUnmix_dispersiveMix hBA η) m
  rwa [heq] at hsum

/-- **Noisy `O(δ)` Joint Recovery of All Dispersive Species:** with `0 < α < 1`, `0 < ρ < 1`
and every frequency contrast below `k_max² √(R/(2π)) ‖η(·,k_j)‖ < (ρ/4) sharpDataRadius((1-α)⁻¹)`,
there are `δ₀ ∈ (0, 1]` and `C ≥ 0` such that for every `δ ∈ (0, δ₀)` and every per-frequency
noisy dataset `‖ϕ_j - Φ_j(η(·,k_j))‖ ≤ δ`, unmixing the purely finite per-frequency
doubly-truncated estimates recovers every species to within `(∑_j ‖B_{mj}‖) (C δ)`. -/
theorem dispersive_helmholtz3D_noisy_jointRecovery {ι σ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype σ] [DecidableEq σ] (k : ι → ℝ) (θ : ι → R3) {kmin kmax : ℝ}
    (hband : IsFrequencyBand k kmin kmax) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ∀ j, ‖spatialProj X hX * spectralProj (Y j) (hY j)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {A : Matrix ι σ ℂ} {B : Matrix σ ι ℂ} (hBA : B * A = 1) (η : σ → SupportedL2 X hX)
    (hη : ∀ j, kmax ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖dispersiveMix A η j‖ <
      (ρ / 4) * sharpDataRadius ((1 - α)⁻¹)) :
    let S := fun j : ι => helmholtz3DSystem (k j) (θ j) hX (hY j) hR hXsub
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C ∧
      ∀ (δ : ℝ) (ϕ : ι → L2R 3), 0 < δ → δ < δ₀ →
        (∀ j, ‖ϕ j - (S j).forwardMap (dispersiveMix A η j)‖ ≤ δ) →
        ∀ m : σ,
          ‖dispersiveUnmix B (fun j => invBornPartialSum (S j)
              (papoulisGerchbergTruncCLM X (Y j) hX (hY j) (optimalTruncOrder α δ)) (ϕ j)
              (max 1 (optimalTruncOrder ρ δ))) m - η m‖ ≤ (∑ j, ‖B m j‖) * (C * δ) := by
  dsimp only
  have hη' : ∀ j, k j ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖dispersiveMix A η j‖ <
      (ρ / 4) * sharpDataRadius ((1 - α)⁻¹) := fun j =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hband.sq_le j) (Real.sqrt_nonneg _)) (norm_nonneg _)) (hη j)
  have hj := fun j : ι => helmholtz3D_doublyTruncated_noisy_optimal_rate (k j) (θ j) hX (hY j)
    hR hXsub (hnorm j) hα0 hα1 hρ0 hρ1 (hη' j)
  dsimp only at hj
  choose δ₀ C hδ₀ hδ₀1 hC hrate using hj
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ₀, Finset.univ.sup' Finset.univ_nonempty C,
    (Finset.lt_inf'_iff _).mpr fun j _ => hδ₀ j, ?_, ?_, ?_⟩
  · obtain ⟨j⟩ := ‹Nonempty ι›
    exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (hδ₀1 j)
  · obtain ⟨j⟩ := ‹Nonempty ι›
    exact (hC j).trans (Finset.le_sup' C (Finset.mem_univ j))
  · intro δ ϕ hδ hδlt hϕ m
    refine norm_dispersiveUnmix_noisy_sub_le hBA η _ (fun j => ?_) m
    have hδj : δ < δ₀ j := hδlt.trans_le (Finset.inf'_le _ (Finset.mem_univ j))
    exact (hrate j δ (ϕ j) hδ hδj (hϕ j)).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C (Finset.mem_univ j)) hδ.le)

end DispersiveHelmholtz3D

/-! ### Section 6: Constructive two-frequency / two-species witness -/

section TwoFrequencyTwoSpeciesWitness

/-- Two illumination wavenumbers `k = (1, 2)`, a band `[1, 2]`. -/
def twoFrequencyBand : Fin 2 → ℝ := ![1, 2]

/-- Two-species dispersive mixing `A = [[1, 1], [1, -1]]`. -/
def twoSpeciesMixing : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

/-- Its inverse `B = [[1/2, 1/2], [1/2, -1/2]]`. -/
def twoSpeciesUnmixing : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]

theorem twoSpeciesUnmixing_mul_mixing : twoSpeciesUnmixing * twoSpeciesMixing = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twoSpeciesUnmixing, twoSpeciesMixing, Matrix.mul_apply, Fin.sum_univ_two]

theorem isFrequencyBand_twoFrequencyBand : IsFrequencyBand twoFrequencyBand 1 2 := by
  refine ⟨one_pos, one_le_two, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [twoFrequencyBand, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- The two species fields `η = (η₀, 2 η₀)` built from one nonzero profile `η₀`. -/
def twoSpeciesFields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (η₀ : E) :
    Fin 2 → E :=
  ![η₀, (2 : ℂ) • η₀]

theorem dispersiveMix_twoSpeciesFields_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (η₀ : E) :
    dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) 0 = (3 : ℂ) • η₀ := by
  simp only [dispersiveMix, Fin.sum_univ_two, twoSpeciesFields, twoSpeciesMixing]
  simp
  module

theorem dispersiveMix_twoSpeciesFields_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (η₀ : E) :
    dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) 1 = -η₀ := by
  simp only [dispersiveMix, Fin.sum_univ_two, twoSpeciesFields, twoSpeciesMixing]
  simp
  module

/-- For `η₀ ≠ 0`, the two species are nonzero and distinct, their two frequency contrasts
`3 η₀` and `-η₀` differ, and each contrast has norm at most `3 ‖η₀‖`. -/
theorem twoSpecies_fields_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {η₀ : E}
    (hη₀ : η₀ ≠ 0) :
    twoSpeciesFields η₀ 0 ≠ 0 ∧ twoSpeciesFields η₀ 1 ≠ 0 ∧
      twoSpeciesFields η₀ 0 ≠ twoSpeciesFields η₀ 1 ∧
      dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) 0 ≠
        dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) 1 ∧
      ∀ j, ‖dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) j‖ ≤ 3 * ‖η₀‖ := by
  have h0 : twoSpeciesFields η₀ 0 = η₀ := rfl
  have h1 : twoSpeciesFields η₀ 1 = (2 : ℂ) • η₀ := rfl
  refine ⟨by rwa [h0], by rw [h1]; exact smul_ne_zero (by norm_num) hη₀, ?_, ?_, ?_⟩
  · rw [h0, h1]
    intro heq
    apply hη₀
    have hsub : η₀ = (2 : ℂ) • η₀ - η₀ := by module
    rw [hsub, ← heq, sub_self]
  · rw [dispersiveMix_twoSpeciesFields_zero, dispersiveMix_twoSpeciesFields_one]
    intro heq
    apply hη₀
    have h4 : (4 : ℂ) • η₀ = 0 := by
      have h43 : (4 : ℂ) • η₀ = (3 : ℂ) • η₀ - -η₀ := by module
      rw [h43, heq, sub_self]
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [dispersiveMix_twoSpeciesFields_zero, norm_smul]
      norm_num
    · rw [dispersiveMix_twoSpeciesFields_one, norm_neg]
      linarith [norm_nonneg η₀]

/-- Explicit FUP setting shared by both frequencies: a positive-volume ball `X ⊆ [-1, 1]³` and the
positive-volume super-Ewald missing mask `Y = superEwaldMask3D 2`, outside both Ewald spheres, with
`‖P_X P_Y‖ ≤ α < 1`. -/
theorem exists_twoFrequency_superEwald_setting :
    ∃ (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
      (_ : X ⊆ cube (-1) 1) (α : ℝ),
      0 < volume X ∧ volume X ≠ ⊤ ∧ 0 < volume Y ∧
      (∀ j : Fin 2, ∀ ζ ∈ Y, |twoFrequencyBand j| / Real.pi < ‖ζ‖) ∧
      ‖spatialProj X hX * spectralProj Y hY‖ ≤ α ∧ α < 1 := by
  obtain ⟨β, C, h₀, _, _, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) (1 / 4) (by norm_num)
  obtain ⟨h, hh_pos, hh_lt_h₀, hh_lt_k⟩ :
      ∃ h : ℝ, 0 < h ∧ h < h₀ ∧ h < (|(2 : ℝ)| / Real.pi + 3)⁻¹ :=
    ⟨min (h₀ / 2) ((|(2 : ℝ)| / Real.pi + 3)⁻¹ / 2),
      lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity))),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))⟩
  have hh_le1 : h / 8 ≤ 1 := by linarith [hh_lt_h₀, hh₀_le]
  have hX : MeasurableSet (Metric.closedBall (0 : R3) (h / 8)) := measurableSet_closedBall
  have hY : MeasurableSet (superEwaldMask3D 2) := measurableSet_superEwaldMask3D 2
  have hXcube : Metric.closedBall (0 : R3) (h / 8) ⊆ cube (-1) 1 :=
    closedBall_zero_subset_cube hh_le1
  have hXpos : 0 < volume (Metric.closedBall (0 : R3) (h / 8)) := by
    rw [volume_closedBall_R3 _ (by positivity)]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hXpor : PorousOnBalls (1 / 4) h 1 (Metric.closedBall (0 : R3) (h / 8)) :=
    porousOnBalls_closedBall (by norm_num) hh_pos.le le_rfl (0 : R3)
  have hYcube : superEwaldMask3D 2 ⊆ cube (-h⁻¹) h⁻¹ :=
    superEwaldMask3D_subset_cube 2 hh_pos hh_lt_k
  have hYpor : PorousOnLines (1 / 4) 1 h⁻¹ (superEwaldMask3D 2) :=
    porousOnLines_superEwaldMask3D 2 h
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h _ _ hX hY ⟨hh_pos, hh_lt_h₀⟩ hXcube hXpor hYcube hYpor
  refine ⟨_, _, hX, hY, hXcube, C * h ^ β, hXpos, measure_closedBall_lt_top.ne,
    volume_superEwaldMask3D_pos 2, fun j ζ hζ => ?_, hnorm, hCh_lt⟩
  have hgt := superEwaldMask3D_outside_ewaldBall 2 hζ
  have hk : |twoFrequencyBand j| ≤ |(2 : ℝ)| := by
    fin_cases j <;> norm_num [twoFrequencyBand]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hk Real.pi_pos.le) hgt

/-- **Constructive Non-Vacuous Two-Frequency / Two-Species Dispersive Recovery Witness:**
For every illumination pair `θ`, with `k = (1, 2)` and `A = [[1, 1], [1, -1]]`, there exist a
positive-volume scatterer `X ⊆ [-1, 1]³`, a positive-volume missing mask `Y` lying strictly
outside the Ewald spheres of BOTH frequencies with `‖P_X P_Y‖ ≤ α < 1`, and two species fields
`η 0 ≠ 0`, `η 1 ≠ 0`, `η 0 ≠ η 1`, whose two frequency contrasts differ, satisfy the explicit
threshold, and are BOTH recovered identically by unmixed per-frequency closed-form Inverse Born
Series. -/
theorem exists_nonvacuous_twoFrequency_twoSpecies_recovery (θ : Fin 2 → R3) :
    ∃ (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
      (hXcube : X ⊆ cube (-1) 1) (α : ℝ),
      0 < volume X ∧ 0 < volume Y ∧
      (∀ j : Fin 2, ∀ ζ ∈ Y, |twoFrequencyBand j| / Real.pi < ‖ζ‖) ∧
      ‖spatialProj X hX * spectralProj Y hY‖ ≤ α ∧ α < 1 ∧
      ∃ η : Fin 2 → SupportedL2 X hX,
        η 0 ≠ 0 ∧ η 1 ≠ 0 ∧ η 0 ≠ η 1 ∧
        dispersiveMix twoSpeciesMixing η 0 ≠ dispersiveMix twoSpeciesMixing η 1 ∧
        (∀ j, (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) *
            ‖dispersiveMix twoSpeciesMixing η j‖ < sharpDataRadius ((1 - α)⁻¹) / 2) ∧
        let S := fun j : Fin 2 => helmholtz3DSystem (twoFrequencyBand j) (θ j) hX hY
          (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
        ∃ K : Fin 2 → (L2R 3 →L[ℂ] SupportedL2 X hX),
          (∀ (j : Fin 2) (ζ : SupportedL2 X hX), K j ((S j).firstBorn ζ) = ζ) ∧
          ∀ m : Fin 2, HasSum (fun n => ∑ j, twoSpeciesUnmixing m j •
            (S j).invBornTerm (K j)
              ((S j).forwardMap (dispersiveMix twoSpeciesMixing η j)) n) (η m) := by
  obtain ⟨X, Y, hX, hY, hXcube, α, hXpos, hXfin, hYpos, hEwald, hnorm, hα⟩ :=
    exists_twoFrequency_superEwald_setting
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hc : 0 ≤ (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * 3 := by positivity
  obtain ⟨η₀, hη₀_ne, -, hη₀_bd⟩ := exists_nonzero_scaled_below
    (supportedIndicator X hX hXfin) (norm_supportedIndicator_pos X hX hXpos hXfin)
    hc (half_pos (sharpDataRadius_pos (inv_nonneg.mpr h1α.le)))
  obtain ⟨hη0, hη1, hη01, hmix01, hnorm_mix⟩ := twoSpecies_fields_spec hη₀_ne
  have hthr : ∀ j, (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) *
      ‖dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) j‖ <
        sharpDataRadius ((1 - α)⁻¹) / 2 := fun j => by
    have hc0 : 0 ≤ (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) := by positivity
    refine lt_of_le_of_lt ?_ hη₀_bd
    calc (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) *
          ‖dispersiveMix twoSpeciesMixing (twoSpeciesFields η₀) j‖
        ≤ (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * (3 * ‖η₀‖) :=
          mul_le_mul_of_nonneg_left (hnorm_mix j) hc0
      _ = (2 : ℝ) ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * 3 * ‖η₀‖ := by ring
  have hD := dispersive_helmholtz3D_jointRecovery twoFrequencyBand θ
    isFrequencyBand_twoFrequencyBand hX (fun _ => Y) (fun _ => hY)
    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube) (fun _ => hnorm) hα
    twoSpeciesUnmixing_mul_mixing
  refine ⟨X, Y, hX, hY, hXcube, α, hXpos, hYpos, hEwald, hnorm, hα,
    twoSpeciesFields η₀, ?_, ?_, ?_, ?_, hthr,
    hD.choose, hD.choose_spec.2.1, fun m => (hD.choose_spec.2.2 _ hthr).2 m⟩
  exacts [hη0, hη1, hη01, hmix01]

end TwoFrequencyTwoSpeciesWitness

end MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography
