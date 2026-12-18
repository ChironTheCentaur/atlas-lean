/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
public import MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D
public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyVoxel3D

/-!
# Physical 3D Diffraction Tomography for Active (Non-Passive) `L²` Media

The `L²` capstone (`physical_diffraction_tomography_3D_L2`, #773) and the Born-branch clause
(`physical_diffraction_tomography_3D` clause 5, #754; voxel form #759) assume a passive contrast,
`Im η ≥ 0`. This file restates all five clauses for an ARBITRARY contrast `η ∈ SupportedL2 X hX`
(gain media included, no bound): clauses 1-3 at a frequency `k > 0` that is not one of `η`'s real
resonances (`ForwardFieldGenericFrequencyL23DND.realResonanceSet`, a countable closed set), clause
4 with no hypothesis, and clause 5 with no passivity and no non-resonance hypothesis (below its
smallness threshold the forward operator is a Neumann-series contraction).

## Main results

* `multiAngle_forwardMap_eq_of_small`: the multi-view data are the physical plane-wave data for any
  contrast below the Born threshold `k² √(R/2π) ‖η‖ < 1` (no passivity).
* **`physical_diffraction_tomography_3D_generic_L2`**: clauses 0-5 for arbitrary `L²` contrasts:
  (0) the real resonant frequencies of every `η` are countable; (1) unique total field solving the
  Helmholtz equation in the distributional sense, (2) plane-wave uniqueness and (3) equality of the
  `L²` CGO scattering transforms, each at non-resonant `k`; (4) Fourier limit of the
  (η-built) CGO transform with an `O(1/s)` rate; (5) stable Born branch on a visible model class.
* `physical_born_branch_voxelClass_generic`, `physical_born_branch_voxelClass_of_ewald_generic`:
  clause 5 on voxel classes with margin `(2/π)³`, without passivity.
* `physical_planeWave_uniqueness_3D_band_L2`: multi-frequency form of clauses 2-3 with no hypothesis
  on the contrasts: data on a frequency band `(a, b)` determine `η` and its CGO transform at every
  non-resonant `k` of the band.

## Honest scope

The exceptional frequencies depend on `η`; no uniformity over a class. Clause 4's constants are
existential and `ξ`-dependent, as in #773.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory FourierTransform Filter Topology Metric Set Laplacian
open scoped SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D
open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D

variable {X : Set R3}

/-- **Physical multi-view data below the Born threshold, any contrast:** if
`k² √(R/2π) ‖η‖ < 1` (as `maxWavenumber`), the multi-view forward map is main's measurement of the
physical plane-wave total fields. No passivity. -/
theorem multiAngle_forwardMap_eq_of_small {ι : Type*} [Fintype ι] (k : ℝ) (θ : ι → R3)
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hlt : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1) :
    (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η =
      multiAngleMeasBilin (fun _ => k) θ hX Y hY η
        (fun j => totalField k hX hR hXsub η (θ j)) := by
  have hG : ‖(multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).G‖ * ‖η‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (norm_multiAngleVolumeBilin_le (fun _ => k) hX hR hXsub) (norm_nonneg _)) hlt
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · funext i
    exact isEmptyElim i
  · have hk2 : k ^ 2 ≤ maxWavenumber (fun _ : ι => k) ^ 2 :=
      sq_le_maxWavenumber_sq (fun _ : ι => k) j
    have hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := by
      refine (Units.oneSub _ ?_).isUnit
      calc ‖helmholtzVolumeBilin k hX hR hXsub η‖
          ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_helmholtzVolumeBilin_le k hX hR hXsub)
            (norm_nonneg _)
        _ ≤ maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ := by
          gcongr
        _ < 1 := hlt
    exact multiAngle_forwardMap_eq k θ hX Y hY hR hXsub hG hunit

/-- **Clause 5 for an arbitrary `L²` contrast:** stable Born branch on a visible model class, below
the explicit threshold. No passivity, no non-resonance hypothesis. -/
theorem physical_born_branch_generic {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX)
    [CompleteSpace V] {c ρ : ℝ} (hc : 0 < c) (hvis : VisibleOn Y hY V c) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (η : SupportedL2 X hX) (hmem : (η : L2R 3) ∈ V)
    (hsmall : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹)) :
    (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η =
        multiAngleMeasBilin (fun _ => k) θ hX Y hY η
          (fun j => totalField k hX hR hXsub η (θ j)) ∧
      (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
          (visibleLeftInverse Y hY V hc hvis)
          ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η) =
        ⟨_, hmem⟩ ∧
      ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
          ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η‖ ≤
            δ →
          ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
              (visibleLeftInverse Y hY V hc hvis) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ := by
  set ηV : V := ⟨_, hmem⟩ with hηV
  have hincl : modelInclusion hV ηV = η := Subtype.ext rfl
  have hsmallV : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηV‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) := hsmall
  have hr : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * c⁻¹ := by positivity
  have hpos := sharpDataRadius_pos hr
  have hle := sharpDataRadius_le_one hr
  have hq1 : ρ / 4 * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) ≤ ρ / 4 :=
    mul_le_of_le_one_right (by positivity) hle
  have hq2 : ρ / 4 * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) ≤
      1 / 2 * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have hhalf : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηV‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) / 2 := by linarith
  have hlt1 : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
      ‖η‖ < 1 := by linarith
  have hrec := (multiAngle_helmholtz3D_closedForm_of_visibleOn (fun _ => k) θ hX Y hY hR hXsub
    hV hc hvis hhalf).tsum_eq
  have hrate := multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn (fun _ => k) θ hX Y hY
    hR hXsub hV hc hvis hρ0 hρ1 hsmallV
  rw [hincl] at hrec hrate
  exact ⟨multiAngle_forwardMap_eq_of_small k θ hX Y hY hR hXsub hlt1, hrec, hrate⟩

/-- **PHYSICAL 3D DIFFRACTION TOMOGRAPHY FOR ACTIVE `L²` MEDIA.** At one `k > 0`, for arbitrary
contrasts `η ∈ SupportedL2 X hX` (no sign, no bound):
(0) every contrast has only countably many real resonant frequencies;
(1) at non-resonant `k`, a unique total field for every plane wave, solving the Helmholtz equation
in the distributional sense;
(2) at `k` non-resonant for both, equal plane-wave far fields force `η₁ = η₂`;
(3) and then the `L²` CGO scattering transforms agree;
(4) the `L²` CGO transform inverts to `𝓕(1_X η)(ξ/2π)` with an `O(1/s)` rate;
(5) below the Born threshold, the stable Born branch on a visible model class. -/
theorem physical_diffraction_tomography_3D_generic_L2 {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) :
    -- 0. Countably many real resonant frequencies, for every contrast
    (∀ η : SupportedL2 X hX, (realResonanceSet hX hR hXsub η).Countable) ∧
    -- 1. Forward problem at a non-resonant frequency
    (∀ η : SupportedL2 X hX, k ∉ realResonanceSet hX hR hXsub η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
      totalField k hX hR hXsub η θ = incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness from plane-wave far fields at a frequency non-resonant for both
    (∀ η₁ η₂ : SupportedL2 X hX, k ∉ realResonanceSet hX hR hXsub η₁ →
      k ∉ realResonanceSet hX hR hXsub η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the L² CGO scattering transform
    (∀ η₁ η₂ : SupportedL2 X hX, k ∉ realResonanceSet hX hR hXsub η₁ →
      k ∉ realResonanceSet hX hR hXsub η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransformL2 hX hR k (η₁ : L2R 3) ξ s hRL =
          cgoScatteringTransformL2 hX hR k (η₂ : L2R 3) ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform with an O(1/s) rate
    (∀ (η : SupportedL2 X hX) (ξ : R3),
      Tendsto (fun s : ℝ =>
          ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k (η : L2R 3) ξ s hRL)
        atTop (𝓝 (𝓕 (X.indicator ((η : L2R 3) : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧ ∀ s : ℝ, c₀ ≤ s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k (η : L2R 3) ξ s hRL -
            𝓕 (X.indicator ((η : L2R 3) : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤ C / s) ∧
    -- 5. Stable Born branch on a visible model class, no passivity
    (∀ {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
      {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ}
      (hc : 0 < c) (hvis : VisibleOn Y hY V c), 0 < ρ → ρ < 1 →
      ∀ (η : SupportedL2 X hX) (hmem : (η : L2R 3) ∈ V),
        maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
          (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) →
        (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η =
          multiAngleMeasBilin (fun _ => k) θ hX Y hY η
            (fun j => totalField k hX hR hXsub η (θ j)) ∧
        (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
            (visibleLeftInverse Y hY V hc hvis)
            ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η) =
          ⟨_, hmem⟩ ∧
        ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
          ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
            ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η‖ ≤ δ →
            ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
                (visibleLeftInverse Y hY V hc hvis) ϕ_δ
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) := by
  have huniq : ∀ η₁ η₂ : SupportedL2 X hX, k ∉ realResonanceSet hX hR hXsub η₁ →
      k ∉ realResonanceSet hX hR hXsub η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → η₁ = η₂ := fun η₁ η₂ h₁ h₂ hdata =>
    planeWave_farField_uniqueness_L2 hk hX hR hXsub η₁ η₂
      (isUnit_of_not_mem_realResonanceSet hX hR hXsub η₁ h₁)
      (isUnit_of_not_mem_realResonanceSet hX hR hXsub η₂ h₂) hdata
  refine ⟨fun η => countable_realResonanceSet hX hR hXsub η, ?_, huniq, ?_, ?_, ?_⟩
  · intro η hη θ hθ
    have hunit := isUnit_of_not_mem_realResonanceSet hX hR hXsub η hη
    refine ⟨⟨totalField k hX hR hXsub η θ,
      totalField_eq_add_of_isUnit k hX hR hXsub _ hunit θ, fun u hu => ?_⟩,
      totalField_eq_add_of_isUnit k hX hR hXsub _ hunit θ,
      totalField_distributional_pde_of_isUnit k hθ hX hR hXsub _ hunit⟩
    exact eq_totalField_of_isUnit k hX hR hXsub _ hunit θ hu
  · intro η₁ η₂ h₁ h₂ hdata ξ s
    obtain rfl := huniq η₁ η₂ h₁ h₂ hdata
    rfl
  · intro η ξ
    exact ⟨tendsto_cgoScatteringTransformL2_eq_fourier hX hR hXsub hk.ne' _ ξ hRL,
      exists_norm_cgoScatteringTransformL2_sub_fourier_le hX hR hXsub hk.ne' _ ξ hRL⟩
  · intro ι _ θ Y hY V hV _ c ρ hc hvis hρ0 hρ1 η hmem hsmall
    exact physical_born_branch_generic hX hR hXsub θ Y hY hV hc hvis hρ0 hρ1 η hmem hsmall

/-- **Multi-frequency clauses 2-3, no hypothesis on the contrasts:** equal plane-wave far fields on
a frequency band `(a, b)`, `0 ≤ a < b`, force `η₁ = η₂` (hence equal `L²` CGO transforms at every
`k`). -/
theorem physical_planeWave_uniqueness_3D_band_L2 (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) (η₁ η₂ : SupportedL2 X hX)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hdata : ∀ k ∈ Ioo a b, SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) :
    η₁ = η₂ ∧ ∀ (k : ℝ) (ξ : R3) (s : ℝ),
      cgoScatteringTransformL2 hX hR k (η₁ : L2R 3) ξ s hRL =
        cgoScatteringTransformL2 hX hR k (η₂ : L2R 3) ξ s hRL := by
  obtain rfl := planeWave_farField_uniqueness_of_Ioo_L2 hX hR hXsub η₁ η₂ ha hab hdata
  exact ⟨rfl, fun _ _ _ => rfl⟩

section Voxel

variable {ι : Type} [Fintype ι] {κ : Type*} [Fintype κ]

/-- **Clause 5 on a voxel class, explicit margin `(2/π)³`, any contrast (no passivity).** -/
theorem physical_born_branch_voxelClass_generic {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (θ : ι → R3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hvox : ∀ i, voxel h (n i) ⊆ X)
    (hQ : nyquistCube h ⊆ (jointMask Y)ᶜ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (η : SupportedL2 X hX) (hmem : (η : L2R 3) ∈ voxelClass hh n)
    (hsmall : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3)) :
    (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η =
        multiAngleMeasBilin (fun _ => k) θ hX Y hY η
          (fun j => totalField k hX hR hXsub η (θ j)) ∧
      (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub
          (voxelClass_le_supportedL2 hh n hX hvox)).invBornSum
          (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
            (visibleOn_voxelClass hh hn Y hY hQ))
          ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η) =
        ⟨_, hmem⟩ ∧
      ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
          ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η‖ ≤
            δ →
          ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub
                (voxelClass_le_supportedL2 hh n hX hvox))
              (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
                (visibleOn_voxelClass hh hn Y hY hQ)) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ := by
  have hsmall' : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / Real.pi) ^ 3)⁻¹) := by
    rwa [inv_two_div_pi_pow]
  exact physical_born_branch_generic hX hR hXsub θ Y hY (voxelClass_le_supportedL2 hh n hX hvox)
    (by positivity) (visibleOn_voxelClass hh hn Y hY hQ) hρ0 hρ1 η hmem hsmall'

/-- **Ewald-aperture voxel form, any contrast:** one view observes its whole Ewald ball and the
mesh is no finer than `√3 π/(2k)`; the inverse Born series recovers `η` exactly below the explicit
threshold. No passivity. -/
theorem physical_born_branch_voxelClass_of_ewald_generic {k : ℝ} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (θ : ι → R3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hvox : ∀ i, voxel h (n i) ⊆ X) {j₀ : ι}
    (hball : closedBall (0 : R3) (k / Real.pi) ⊆ (Y j₀)ᶜ)
    (hmesh : Real.sqrt 3 / (2 * h) ≤ k / Real.pi) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (η : SupportedL2 X hX) (hmem : (η : L2R 3) ∈ voxelClass hh n)
    (hsmall : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (Real.pi / 2) ^ 3)) :
    (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub
          (voxelClass_le_supportedL2 hh n hX hvox)).invBornSum
          (visibleLeftInverse Y hY (voxelClass hh n) (by positivity)
            (visibleOn_voxelClass_of_closedBall hh hn Y hY (by exact_mod_cast hmesh) hball))
          ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η) =
        ⟨_, hmem⟩ := by
  have hsmall' : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * ((2 / Real.pi) ^ 3)⁻¹) := by
    rwa [inv_two_div_pi_pow]
  exact (physical_born_branch_generic hX hR hXsub θ Y hY
    (voxelClass_le_supportedL2 hh n hX hvox) (by positivity)
    (visibleOn_voxelClass_of_closedBall hh hn Y hY (by exact_mod_cast hmesh) hball) hρ0 hρ1
    η hmem hsmall').2.1

end Voxel

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomographyGeneric3D
