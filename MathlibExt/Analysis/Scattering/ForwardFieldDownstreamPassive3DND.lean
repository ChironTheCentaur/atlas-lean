/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
public import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND
public import MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
public import MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

/-!
# Downstream Corollaries of Forward Field Existence at Real `k` (DT closure link 1)

`ForwardFieldExistencePassive3DND` proves the non-resonance hypothesis
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)` for every `k > 0` and every contrast
`η ∈ SupportedL2 X hX` with `0 ≤ Im η` and `‖η‖ ≤ B` a.e. on `X`. This file discharges that
hypothesis in every public theorem of `Scattering` that carries it for a concrete real-`k`
outgoing 3D Helmholtz system. Each corollary is the original statement, copied programmatically,
with the non-resonance binder replaced by `k > 0` (when absent), passivity (when not already
implied by a hypothesis of the original) and an essential bound on `η`; the proof is the
original theorem applied to the link-1 discharge. The original theorems are unchanged.

Kinds of hypothesis discharged:
* A: `IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)` (`OpticalTheoremAndReciprocity3DND`,
  `ScatteringMatrixUnitarity3DND`); passivity comes from `hpassive`, `hreal` (`Im η = 0`) or
  `habsorb` (`Im η > 0`) where the original already assumes it;
* B: `IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star)`
  (undamped `γ = 0` member of the damping family);
* C: `IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star)`
  (block-diagonal over the views, every `k_v j > 0`);
* D: kind C at an `L^∞` contrast `lInfToSupportedL2ND η`: only passivity of `η` is needed;
* E: kind C at `lInfToSupportedL2ND (I • σ)` with `σ` real and `≥ 0`: the original's own
  hypotheses already give passivity, so the corollary has NO extra hypothesis.

## Honest scope

Contrasts must be essentially bounded (link 1 does not cover main's `L²` class) and passive; the
wavenumbers must be positive. Theorems stated for an abstract `LippmannSchwingerSystem` keep
their hypothesis: it is discharged only once they are instantiated at a concrete system above.
Private theorems are not wrapped.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

/-! ## The link-1 discharges for the concrete systems -/

section Discharge

open MeasureTheory Complex Filter Set Metric
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

variable {X : Set R3} {R : ℝ}

/-- Kind B: the undamped (`γ = 0`) member of main's damping family is non-resonant for every
`k > 0` and every passive bounded contrast. -/
theorem isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
    {ι : Type*} [Fintype ι] (k : ℝ) (θ : R3) (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hk : 0 < k) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) :
    IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η) := by
  have hG : (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G =
      helmholtzVolumeBilin k hX hR hXsub :=
    dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz k hX hR hXsub
  rw [hG]
  exact isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded hX hk hR hXsub η hpassive hη

/-- Kind C: the multi-angle / multi-frequency system is non-resonant when every view has a
positive wavenumber and the contrast is passive and bounded (block-diagonal over the views). -/
theorem isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded
    {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hk : ∀ j, 0 < k j) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) {B : ℝ}
    (hη : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : L2R 3) y‖ ≤ B) :
    IsUnit (1 - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G η) :=
  (blockDiag_pi_LInfR3_isUnit_iff (fun j => 1 - helmholtzVolumeBilin (k j) hX hR hXsub η)
    (1 - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G η) (fun _ _ => rfl)).mpr
    fun j =>
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded hX (hk j) hR hXsub η hpassive hη

/-- The `L²` contrast of an `L^∞` contrast agrees with it a.e. on `X`. -/
theorem ae_restrict_lInfToSupportedL2ND_eq (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R 3) y = (η : R3 → ℂ) y := by
  filter_upwards [ae_restrict_of_ae (contrastExtL2ND_coeFn hX hR hXsub η), ae_restrict_mem hX]
    with y hy hmem
  rw [lInfToSupportedL2ND_coe, hy]
  simp [contrastExtND, hmem]

/-- Kind D: at an `L^∞` contrast only passivity is needed (the bound is `‖η‖`). -/
theorem isUnit_one_sub_multiAngleHelmholtz3DSystem_G_lInf_of_passive
    {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hk : ∀ j, 0 < k j) (η : LInfR3 X)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    IsUnit (1 - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G
      (lInfToSupportedL2ND hX hR hXsub η)) := by
  have he := ae_restrict_lInfToSupportedL2ND_eq hX hR hXsub η
  refine isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded k θ hX Y hY hR hXsub
    hk _ (B := ‖η‖) ?_ ?_
  · filter_upwards [he, hpassive] with y hy hp
    rw [hy]
    exact hp
  · filter_upwards [he, ae_norm_le_norm_LInfR3 η] with y hy hb
    rw [hy]
    exact hb

/-- Kind E: the purely absorbing contrast `I • σ` with `σ` real and nonnegative is passive. -/
theorem isUnit_one_sub_multiAngleHelmholtz3DSystem_G_I_smul_of_nonneg
    {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hk : ∀ j, 0 < k j) (σ : LInfR3 X)
    (hσ : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    IsUnit (1 - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G
      (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ))) := by
  refine isUnit_one_sub_multiAngleHelmholtz3DSystem_G_lInf_of_passive k θ hX Y hY hR hXsub hk _ ?_
  filter_upwards [Lp.coeFn_smul Complex.I σ, hσ] with y hy hs
  rw [hy, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
  simpa using hs.1

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end Discharge

/-! ## Corollaries of `OpticalTheoremAndReciprocity3DND` -/

section OpticalTheoremAndReciprocity3DND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
open MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-- Corollary of `OpticalTheoremAndReciprocity3DND.farFieldAmplitude3D_reciprocity` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem farFieldAmplitude3D_reciprocity_of_passive_of_bounded
    (k : ℝ) (θ ω : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    :
    let R_op := Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)
    farFieldAmplitude3D k η (R_op (incidentPlaneWave k θ X)) ω =
      farFieldAmplitude3D k η (R_op (incidentPlaneWave k (-ω) X)) (-θ) :=
  OpticalTheoremAndReciprocity3DND.farFieldAmplitude3D_reciprocity
    (k := k) (θ := θ) (ω := ω) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `OpticalTheoremAndReciprocity3DND.generalized_optical_theorem_3D` with its non-
resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem generalized_optical_theorem_3D_of_passive_of_bounded
    {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    (farFieldAmplitude3D k η u θ).im =
      k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) +
        k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)) :=
  OpticalTheoremAndReciprocity3DND.generalized_optical_theorem_3D
    (k := k) (hk := hk) (θ := θ) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (u := u) (hu := hu)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `OpticalTheoremAndReciprocity3DND.optical_theorem_lossless_3D` with its non-
resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem optical_theorem_lossless_3D_of_bounded {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    (farFieldAmplitude3D k η u θ).im =
      k / (4 * Real.pi) *
        (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)) :=
  OpticalTheoremAndReciprocity3DND.optical_theorem_lossless_3D
    (k := k) (hk := hk) (θ := θ) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hreal := hreal) (u := u) (hu := hu)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η (hreal.mono fun _ h => h.symm.le) hbdd)

/-- Corollary of
`OpticalTheoremAndReciprocity3DND.forward_extinction_controls_total_scattering_3D` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem forward_extinction_controls_total_scattering_3D_of_bounded
    {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 ≤ (farFieldAmplitude3D k η u θ).im ∧
      k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)) ≤
        (farFieldAmplitude3D k η u θ).im ∧
      ((farFieldAmplitude3D k η u θ).im = 0 →
        ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) :=
  OpticalTheoremAndReciprocity3DND.forward_extinction_controls_total_scattering_3D
    (k := k) (hk := hk) (θ := θ) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hpassive := hpassive) (u := u) (hu := hu)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `OpticalTheoremAndReciprocity3DND.no_invisible_absorbing_scatterer_3D` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem no_invisible_absorbing_scatterer_3D_of_bounded {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) (hXpos : (volume : Measure R3) X ≠ 0) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (habsorb : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 < (farFieldAmplitude3D k η u θ).im ∧ farFieldAmplitude3D k η u θ ≠ 0 :=
  OpticalTheoremAndReciprocity3DND.no_invisible_absorbing_scatterer_3D
    (k := k) (hk := hk) (θ := θ) (X := X) (hX := hX) (hXpos := hXpos) (R := R) (hR := hR)
    (hXsub := hXsub) (η := η) (habsorb := habsorb) (u := u) (hu := hu)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η (habsorb.mono fun _ h => h.le) hbdd)

/-- Corollary of
`OpticalTheoremAndReciprocity3DND.no_invisible_passive_absorbing_scatterer_of_ne_zero_3D`
with its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem no_invisible_passive_absorbing_scatterer_of_ne_zero_3D_of_bounded
    {k : ℝ} (hk : 0 < k) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX} (hη_ne : η ≠ 0)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (him_zero_imp : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((η : L2R 3) y).im = 0 → (η : L2R 3) y = 0)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 < (farFieldAmplitude3D k η u θ).im ∧ farFieldAmplitude3D k η u θ ≠ 0 :=
  OpticalTheoremAndReciprocity3DND.no_invisible_passive_absorbing_scatterer_of_ne_zero_3D
    (k := k) (hk := hk) (θ := θ) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hη_ne := hη_ne) (hpassive := hpassive) (him_zero_imp := him_zero_imp) (u := u) (hu := hu)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end OpticalTheoremAndReciprocity3DND

/-! ## Corollaries of `ScatteringMatrixUnitarity3DND` -/

section ScatteringMatrixUnitarity3DND

open scoped RealInnerProductSpace FourierTransform ComplexConjugate ENNReal NNReal Topology
open MeasureTheory Filter Metric Set ContinuousLinearMap
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-- Corollary of `ScatteringMatrixUnitarity3DND.generalized_optical_relation_3D` with its non-
resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem generalized_optical_relation_3D_of_passive_of_bounded
    {k : ℝ} (hk : 0 < k) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    {u₁ u₂ : LInfR3 X}
    (hu₁ : u₁ - helmholtzVolumeBilin k hX hR hXsub η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - helmholtzVolumeBilin k hX hR hXsub η u₂ = incidentPlaneWave k θ₂ X) :
    farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
      Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y) +
        Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ ω : Metric.sphere (0 : R3) 1,
            starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
              farFieldAmplitude3D k η u₁ (ω : R3)
            ∂((volume : Measure R3).toSphere)) :=
  ScatteringMatrixUnitarity3DND.generalized_optical_relation_3D
    (k := k) (hk := hk) (θ₁ := θ₁) (θ₂ := θ₂) (X := X) (hX := hX) (R := R) (hR := hR)
    (hXsub := hXsub) (η := η) (u₁ := u₁) (u₂ := u₂) (hu₁ := hu₁) (hu₂ := hu₂)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.generalized_optical_relation_lossless_3D` with
its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem generalized_optical_relation_lossless_3D_of_bounded
    {k : ℝ} (hk : 0 < k) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {u₁ u₂ : LInfR3 X}
    (hu₁ : u₁ - helmholtzVolumeBilin k hX hR hXsub η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - helmholtzVolumeBilin k hX hR hXsub η u₂ = incidentPlaneWave k θ₂ X) :
    farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
      Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
            farFieldAmplitude3D k η u₁ (ω : R3)
          ∂((volume : Measure R3).toSphere)) :=
  ScatteringMatrixUnitarity3DND.generalized_optical_relation_lossless_3D
    (k := k) (hk := hk) (θ₁ := θ₁) (θ₂ := θ₂) (X := X) (hX := hX) (R := R) (hR := hR)
    (hXsub := hXsub) (η := η) (hreal := hreal) (u₁ := u₁) (u₂ := u₂) (hu₁ := hu₁) (hu₂ := hu₂)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η (hreal.mono fun _ h => h.symm.le) hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.planeWaveTotalField3D_lippmannSchwinger` with
its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem planeWaveTotalField3D_lippmannSchwinger_of_passive_of_bounded
    (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (θ : R3) :
    planeWaveTotalField3D k hX hR hXsub η θ -
      helmholtzVolumeBilin k hX hR hXsub η (planeWaveTotalField3D k hX hR hXsub η θ) =
      incidentPlaneWave k θ X :=
  ScatteringMatrixUnitarity3DND.planeWaveTotalField3D_lippmannSchwinger
    (k := k) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (θ := θ)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.herglotzWavefield3D_lippmannSchwinger` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem herglotzWavefield3D_lippmannSchwinger_of_passive_of_bounded
    (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (g : L2S2) :
    herglotzWavefield3D k hX hR hXsub η g -
        helmholtzVolumeBilin k hX hR hXsub η (herglotzWavefield3D k hX hR hXsub η g) =
      ∫ θ : S2, g θ • incidentPlaneWave k (θ : R3) X ∂σS2 :=
  ScatteringMatrixUnitarity3DND.herglotzWavefield3D_lippmannSchwinger
    (k := k) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (g := g)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.scatteringMatrix3D_herglotz_energy_identity`
with its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem scatteringMatrix3D_herglotz_energy_identity_of_passive_of_bounded
    {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (g h : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let Hg := herglotzWavefield3D k hX hR hXsub η g
    let Hh := herglotzWavefield3D k hX hR hXsub η h
    inner ℂ (S g) (S h) =
      inner ℂ g h -
        ((k ^ 3 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
          (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (Hg y) * Hh y) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_herglotz_energy_identity
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (g := g)
    (h := h)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.scatteringMatrix3D_norm_sq_eq` with its non-
resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem scatteringMatrix3D_norm_sq_eq_of_passive_of_bounded {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (g : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let Hg := herglotzWavefield3D k hX hR hXsub η g
    ‖S g‖ ^ 2 = ‖g‖ ^ 2 -
      k ^ 3 / (4 * Real.pi ^ 2) * (∫ y in X, ((η : L2R 3) y).im * ‖Hg y‖ ^ 2) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_norm_sq_eq
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (g := g)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.farFieldOp3D_adjoint_eq_reciprocity` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem farFieldOp3D_adjoint_eq_reciprocity_of_passive_of_bounded
    (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (h : L2S2) :
    let F := farFieldOp3D k hX hR hXsub η
    (ContinuousLinearMap.adjoint F) h =
      reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h)) :=
  ScatteringMatrixUnitarity3DND.farFieldOp3D_adjoint_eq_reciprocity
    (k := k) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (h := h)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.scatteringMatrix3D_adjoint_eq_reciprocity` with
its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem scatteringMatrix3D_adjoint_eq_reciprocity_of_passive_of_bounded
    (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (h : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    (ContinuousLinearMap.adjoint S) h =
      reciprocityInvolutionS2 (S (reciprocityInvolutionS2 h)) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_adjoint_eq_reciprocity
    (k := k) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (h := h)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.scatteringMatrix3D_contractive_of_passive` with
its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem scatteringMatrix3D_contractive_of_passive_of_bounded {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := scatteringMatrix3D k hX hR hXsub η
    (∀ g : L2S2, ‖S g‖ ≤ ‖g‖) ∧ ‖S‖ ≤ 1 ∧
      (∀ h : L2S2, ‖(ContinuousLinearMap.adjoint S) h‖ ≤ ‖h‖) ∧
      ‖ContinuousLinearMap.adjoint S‖ ≤ 1 :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_contractive_of_passive
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hpassive := hpassive)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η hpassive hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.scatteringMatrix3D_mem_unitary_of_lossless` with
its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem scatteringMatrix3D_mem_unitary_of_lossless_of_bounded {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    let S := scatteringMatrix3D k hX hR hXsub η
    star S * S = 1 ∧ S * star S = 1 ∧ S ∈ unitary (L2S2 →L[ℂ] L2S2) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_mem_unitary_of_lossless
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hreal := hreal)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η (hreal.mono fun _ h => h.symm.le) hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.farFieldOp3D_isStarNormal_of_lossless` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem farFieldOp3D_isStarNormal_of_lossless_of_bounded {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    IsStarNormal (farFieldOp3D k hX hR hXsub η) :=
  ScatteringMatrixUnitarity3DND.farFieldOp3D_isStarNormal_of_lossless
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hreal := hreal)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η (hreal.mono fun _ h => h.symm.le) hbdd)

/-- Corollary of `ScatteringMatrixUnitarity3DND.scatteringMatrix3D_and_farFieldOp3D_eigenvalue_c
ircle_of_lossless` with its non-resonance hypothesis `hunit` discharged by link 1 (kind A). -/
theorem scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless_of_bounded
    {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η : L2R 3) y)‖ ≤ Bη)
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let F := farFieldOp3D k hX hR hXsub η
    (∀ (lam : ℂ) (g : L2S2), g ≠ 0 → S g = lam • g → ‖lam‖ = 1) ∧
      (∀ (μ : ℂ) (g : L2S2), g ≠ 0 → F g = μ • g →
        ‖μ - (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi / k ∧ 0 ≤ μ.im) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hreal := hreal)
    (hunit :=
      isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
        hX hk hR hXsub η (hreal.mono fun _ h => h.symm.le) hbdd)

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end ScatteringMatrixUnitarity3DND

/-! ## Corollaries of `LimitingAbsorptionHelmholtz3DND` -/

section LimitingAbsorptionHelmholtz3DND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-- Corollary of `LimitingAbsorptionHelmholtz3DND.helmholtz3DBeyondBornPhysicalWavefieldCert_of_
dampedAbsorption_zero` with its non-resonance hypothesis `hunit` discharged by link 1 (kind
B). -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero_of_passive_of_bounded
    {ι : Type*}
    [Fintype ι] (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    :
    let S_m := multiAngleHelmholtz3DSystem (fun _ : ι => k) (fun _ : ι => θ) hX Y hY hR hXsub
    IsUnit (1 - S_m.G η_star) ∧
      (∀ j : ι, resolventTotalField S_m η_star j =
        resolventTotalField (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star) ∧
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
        hX Y hY hR hXsub η_star :=
  helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero
    (ι := ι) (k := k) (θ := θ) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of `LimitingAbsorptionHelmholtz3DND.exists_distortedBorn_leftInv_undampedHelmholtz
3D_of_nonvanishing` with its non-resonance hypothesis `hunit` discharged by link 1 (kind B). -/
theorem exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing_of_passive_of_bounded
    {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star x‖) :
    let S₀ := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0
    ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K_multi (distortedBornDeriv S₀ η_star x) = x :=
  LimitingAbsorptionHelmholtz3DND.exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (hT := hT) (η_star := η_star) (c0 := c0) (hc0_pos := hc0_pos)
    (hu_pos := hu_pos)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of
`LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_wavefield_and_forwardMap`
with its non-resonance hypothesis `hunit` discharged by link 1 (kind B). -/
theorem limiting_absorption_beyondBorn_wavefield_and_forwardMap_of_passive_of_bounded
    {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall :
      ‖lsResolvent (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star‖ *
        (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi)) * γ * ‖η_star‖) ≤ 1 / 2) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let R₀ := lsResolvent (S 0) η_star
    let C_L := k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    IsUnit (1 - (S γ).G η_star) ∧
      ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
      ‖lsResolvent (S γ) η_star - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * γ ∧
      ‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * γ ∧
      ‖resolventForwardMap (S γ) η_star - resolventForwardMap (S 0) η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * γ :=
  LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_wavefield_and_forwardMap
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (η_star := η_star) (γ := γ) (hγ := hγ) (hsmall := hsmall)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of `LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_beyondBorn_3D`
with its non-resonance hypothesis `hunit` discharged by link 1 (kind B). -/
theorem tendsto_limiting_absorption_beyondBorn_3D_of_passive_of_bounded {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (∀ γ ∈ Set.Icc (0 : ℝ) γ₀, IsUnit (1 - (S γ).G η_star)) ∧
      Tendsto (fun γ : ℝ => resolventTotalField (S γ) η_star) (𝓝[≥] 0)
        (𝓝 (resolventTotalField (S 0) η_star)) ∧
      Tendsto (fun γ : ℝ => resolventForwardMap (S γ) η_star) (𝓝[≥] 0)
        (𝓝 (resolventForwardMap (S 0) η_star)) :=
  LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_beyondBorn_3D
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (η_star := η_star)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of
`LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_dbim_tube_transfer` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind B). -/
theorem limiting_absorption_beyondBorn_dbim_tube_transfer_of_passive_of_bounded
    {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX)
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (hleft : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let C_Φ := 2 * ‖lsResolvent (S 0) η_star‖ ^ 2 *
      (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))) * ‖η_star‖ ^ 2
    ∃ (γ₀ r_t R_t : ℝ), 0 < γ₀ ∧ 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (γ : ℝ) (η_bg : SupportedL2 X hX),
        γ ∈ Set.Icc (0 : ℝ) γ₀ → ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := clmLeftInvPerturb K_star
          (distortedBornDeriv (S 0) η_star) (distortedBornDeriv (S γ) η_bg)
        IsUnit (1 - (S γ).G η_bg) ∧
          (∀ x : SupportedL2 X hX, K_bg (distortedBornDeriv (S γ) η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η_target : SupportedL2 X hX, ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (ϕ_δ : ι → L2R 3) (δ : ℝ),
            0 ≤ δ → 8 * κ_star * (δ + C_Φ * γ) ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap (S 0) η_star‖ ≤ δ →
            ∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg ϕ_δ η_bg n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 8 * κ_star * (δ + C_Φ * γ)) :=
  LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_dbim_tube_transfer
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (η_star := η_star) (K_star := K_star) (hleft := hleft) (κ_star := κ_star)
    (hK_le := hK_le)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of
`LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_farFieldAmplitude3D` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind B). -/
theorem tendsto_limiting_absorption_farFieldAmplitude3D_of_passive_of_bounded
    {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    Tendsto (fun γ : ℝ =>
        dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir)
      (𝓝[≥] 0)
      (𝓝 (farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir)) :=
  LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_farFieldAmplitude3D
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (η_star := η_star) (ω_dir := ω_dir) (hω := hω)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end LimitingAbsorptionHelmholtz3DND

/-! ## Corollaries of `MultiAngleDampedHelmholtzZeroHypND` -/

section MultiAngleDampedHelmholtzZeroHypND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-- Corollary of
`MultiAngleDampedHelmholtzZeroHypND.multiAngle_limiting_absorption_beyondBorn_3D` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind C). -/
theorem multiAngle_limiting_absorption_beyondBorn_3D_of_passive_of_bounded {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hk : ∀ j, 0 < k_v j)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let R₀ := lsResolvent S₀ η_star
    let C_L := maxWavenumber k_v ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    let P_pos : Set (ι → ℝ) := {γ | ∀ v, 0 ≤ γ v}
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ →
        IsUnit (1 - (S γ).G η_star) ∧
        ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
        ‖resolventTotalField (S γ) η_star - resolventTotalField S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * ‖γ‖ ∧
        ‖resolventForwardMap (S γ) η_star - resolventForwardMap S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * ‖γ‖) ∧
      Tendsto (fun γ : ι → ℝ => resolventTotalField (S γ) η_star) (𝓝[P_pos] 0)
        (𝓝 (resolventTotalField S₀ η_star)) ∧
      Tendsto (fun γ : ι → ℝ => resolventForwardMap (S γ) η_star) (𝓝[P_pos] 0)
        (𝓝 (resolventForwardMap S₀ η_star)) ∧
      (∀ (v : ι) {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun γ : ι → ℝ =>
            dampedFarFieldAmplitude3D (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) ω_dir)
          (𝓝[P_pos] 0)
          (𝓝 (farFieldAmplitude3D (k_v v) η_star (resolventTotalField S₀ η_star v) ω_dir))) :=
  MultiAngleDampedHelmholtzZeroHypND.multiAngle_limiting_absorption_beyondBorn_3D
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star)
    (hunit :=
      isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded
        k_v θ_v hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of `MultiAngleDampedHelmholtzZeroHypND.multiAngle_absorbing_dampingAnnealing_to_un
damped_helmholtz3D` with its non-resonance hypothesis `hunit0` discharged by link 1 (kind
E). -/
theorem multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D_of_nonneg
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ v, 0 < k_v v) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    (γ_max : ι → ℝ) (hγ_max : ∀ v, 0 < γ_max v)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R L : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (v₀ : ι) (hT₀ : ‖spatialProj X hX * spectralProj (Y v₀) (hY v₀)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star v₀ x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      IsUnit (1 - (multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max t).G η_star) ∧
      MultiAngleDampedHelmholtz3DPhysicalCert k_v θ_v (fun v => (1 - t) * γ_max v) k_v
        hX Y hY hR hXsub η_star) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    MultiAngleDampingAnnealingSpatialArrayCert3D k_v θ_v hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η_abs :=
  MultiAngleDampedHelmholtzZeroHypND.multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D
    (ι := ι) (k_v := k_v) (hk := hk) (θ_v := θ_v) (hθ := hθ) (γ_max := γ_max) (hγ_max := hγ_max)
    (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (L := L) (hR := hR) (hXsub := hXsub)
    (hRL := hRL) (v₀ := v₀) (hT₀ := hT₀) (σ := σ) (hσ_nn := hσ_nn) (hnonvan := hnonvan)
    (hunit0 :=
      isUnit_one_sub_multiAngleHelmholtz3DSystem_G_I_smul_of_nonneg
        k_v θ_v hX Y hY hR hXsub hk σ hσ_nn)

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end MultiAngleDampedHelmholtzZeroHypND

/-! ## Corollaries of `DampedSommerfeldRadiation3DND` -/

section DampedSommerfeldRadiation3DND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-- Corollary of `DampedSommerfeldRadiation3DND.tendsto_limiting_absorption_exterior_3D` with
its non-resonance hypothesis `hunit` discharged by link 1 (kind B). -/
theorem tendsto_limiting_absorption_exterior_3D_of_passive_of_bounded {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hk : 0 < k)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    (∀ {x : R3}, R < ‖x‖ →
      Tendsto (fun γ : ℝ => dampedHelmholtzVolumeRaw k γ k η_star
          (resolventTotalField (S γ) η_star) x)
        (𝓝[≥] 0) (𝓝 (helmholtzVolumeRaw k η_star (resolventTotalField (S 0) η_star) x))) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
      Tendsto (fun γ : ℝ =>
          deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ k η_star
            (resolventTotalField (S γ) η_star) (t • ω_dir)) r)
        (𝓝[≥] 0)
        (𝓝 (deriv (fun t : ℝ => helmholtzVolumeRaw k η_star
          (resolventTotalField (S 0) η_star) (t • ω_dir)) r))) :=
  DampedSommerfeldRadiation3DND.tendsto_limiting_absorption_exterior_3D
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (η_star := η_star)
    (hunit :=
      isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive_of_bounded
        k θ hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of
`DampedSommerfeldRadiation3DND.tendsto_multiAngle_limiting_absorption_exterior_3D` with its
non-resonance hypothesis `hunit` discharged by link 1 (kind C). -/
theorem tendsto_multiAngle_limiting_absorption_exterior_3D_of_passive_of_bounded
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hk : ∀ j, 0 < k_v j)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
    ∀ v : ι,
      (∀ {x : R3}, R < ‖x‖ →
        Tendsto (fun γ : ι → ℝ =>
            dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) x)
          (𝓝[P_pos] 0)
          (𝓝 (helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) x))) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
        Tendsto (fun γ : ι → ℝ =>
            deriv (fun t : ℝ =>
              dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
                (resolventTotalField (S γ) η_star v) (t • ω_dir)) r)
          (𝓝[P_pos] 0)
          (𝓝 (deriv (fun t : ℝ =>
            helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) (t • ω_dir)) r))) :=
  DampedSommerfeldRadiation3DND.tendsto_multiAngle_limiting_absorption_exterior_3D
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star)
    (hunit :=
      isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded
        k_v θ_v hX Y hY hR hXsub hk η_star hpassive hbdd)

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end DampedSommerfeldRadiation3DND

/-! ## Corollaries of `SpatialArrayBeyondBornDBIMTomographyND` -/

section SpatialArrayBeyondBornDBIMTomographyND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

namespace MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

/-- Corollary of `SpatialArrayBeyondBornDBIMTomographyND.helmholtz3DBeyondBornPhysicalWavefieldC
ert_of_isUnit` with its non-resonance hypothesis `hunit` discharged by link 1 (kind C). -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit_of_passive_of_bounded
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hk : ∀ j, 0 < k_v j)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {Bη : ℝ}
    (hbdd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖((η_star : L2R 3) y)‖ ≤ Bη)
    :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star :=
  SpatialArrayBeyondBornDBIMTomographyND.helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star)
    (hunit :=
      isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive_of_bounded
        k_v θ_v hX Y hY hR hXsub hk η_star hpassive hbdd)

/-- Corollary of `SpatialArrayBeyondBornDBIMTomographyND.helmholtz3D_spatialArray_beyondBorn_tri
pleAdaptive_recon` with its non-resonance hypothesis `hunit_star` discharged by link 1 (kind
D). -/
theorem helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfR3 X) (hη : ‖η‖ ≤ M_η)
    (hk : ∀ j, 0 < k_v j)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im)
    (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (hleft_star : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub)
        (lInfToSupportedL2ND hX hR hXsub η) x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) (hκ_pos : 0 < κ_star) :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
        (lInfToSupportedL2ND hX hR hXsub η) ∧
      ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
        ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
          0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂
            (2 * r_lock) ∧
          Helmholtz3DSpatialArrayBeyondBornGuarantee k_v θ_v hX Y hY hR hXsub hk₀ hRL
            (by linarith only [hR, hRL]) hφ hθp hM_η η K_star κ_star r_lock R_db M_db α S_H :=
  SpatialArrayBeyondBornDBIMTomographyND.helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (k₀ := k₀) (hk₀ := hk₀) (L := L) (hRL := hRL) (φ₁ := φ₁) (φ₂ := φ₂)
    (θ₁ := θ₁) (θ₂ := θ₂) (M_η := M_η) (hφ := hφ) (hθp := hθp) (hM_η := hM_η) (η := η) (hη := hη)
    (K_star := K_star) (hleft_star := hleft_star) (κ_star := κ_star) (hK_le := hK_le)
    (hκ_pos := hκ_pos)
    (hunit_star :=
      isUnit_one_sub_multiAngleHelmholtz3DSystem_G_lInf_of_passive
        k_v θ_v hX Y hY hR hXsub hk η hpassive)

end MathlibExt.Analysis.Scattering.ForwardFieldDownstreamPassive3DND

end SpatialArrayBeyondBornDBIMTomographyND

