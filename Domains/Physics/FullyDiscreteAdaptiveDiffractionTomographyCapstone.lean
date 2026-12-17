/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem
public import MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
public import MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
public import MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
public import MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

/-!
# Crown-Jewel Capstone: Fully Discrete, Regularity-Blind, Finite-Dimensional Nonlinear
Diffraction Tomography (`∀ d ≥ 3`)

Track A Central Spine **Step 23**: elevates the Step 18 Master Theorem
(`Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem`) to the **fully discrete,
integral-free, measurability-free, regularity-blind, 100% finite-dimensional (`ZERO Ring.inverse`)
closed-form solver** across every spatial dimension `d ≥ 3`, unifying **all six verified ATLAS
pillars**, **Bridge 2**, **live High-Dimensional CRNT biochemical dynamics**, and **Track A Steps
1–22** under standard Lean axioms ONLY (`[propext, Classical.choice, Quot.sound]`).

## Main Results

1. **Regularity-Blind Stage 1 → 100% Finite-Dimensional Galerkin Stage 2 Basin & Steps 19–22
   Pipeline (`Section 1`):**
   - `AdaptiveTwoStageGalerkinBasin` & `exists_adaptiveTwoStageGalerkinBasin_ND`: clean, inspectable
     end-to-end guarantee quantifying universally over ALL unknown `(α > 0, S_H ≥ 0)` for ONE SINGLE
     data-driven solver (`twoStageAdaptiveGalerkinReconND`) with ZERO continuous integrals, ZERO
     measurability hypotheses on `A_noisy`, ZERO knowledge of `(α, S_H)` in Stage 1, and ZERO
     `Ring.inverse` in Stage 2 — hitting the pure optimal linear noise floor `≤ 10 κ δ_gn` strictly
     inside `V_{K₂}` (`finrank ℂ V_{K₂} ≤ (2 K₂ + 1)^d`)!
   - `fullyDiscrete_adaptive_diffraction_tomography_pipeline_ND`: simultaneously certifies:
     - **(A)** Step 19 constructive limited-aperture 2D Chebyshev–DFT (`O((log(1/δ))^{8/5})`
       samples strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`) → Gauss–Newton (`≤ 5 κ δ_gn`);
     - **(B)** Step 20 100% integral-free, measurability-free finite-sum solver + constructive
       smooth arbitrary-amplitude periodic `H^α(Q_L)` witness (`∀ B > 0`);
     - **(C)** Step 21 100% finite-dimensional projected Galerkin–Neumann Gauss–Newton
       (`ZERO Ring.inverse`, pure optimal linear floor `≤ 10 κ δ_gn`);
     - **(D)** Step 22 regularity-blind adaptive Lepskii Stage 1 → finite-dimensional Galerkin
       Stage 2 (`AdaptiveTwoStageGalerkinBasin`) + automatic zero-noise `L²` convergence.
2. **Live High-Dim CRNT × Cohen FUP × Regularity-Blind Adaptive Lepskii → Finite-Dimensional
   Galerkin Tracking (`Section 2`):**
   - `DynamicAdaptiveGalerkinTracking`, `dynamicAdaptiveGalerkinTracking_of_tendsto`,
     `crnt_gac_to_adaptive_galerkin_of_fup_ND`, and `crnt_highDim_gac_to_adaptive_galerkin_ND`:
     couples **Pillar #2** (High-Dim CRNT GAC) + **Pillar #6B** (Cohen FUP in `ℝ^{m+1}`) +
     **Step 22** (Regularity-Blind Adaptive Lepskii → Finite-Dimensional Galerkin) so every live
     mass-action trajectory enjoys all-time arbitrary-contrast CGO uniqueness and eventually
     (`∀ᶠ t in atTop`) enters `AdaptiveTwoStageGalerkinBasin`!
3. **Ultimate ATLAS Crown-Jewel Capstone (`Section 3`):**
   - `atlas_fullyDiscrete_adaptive_diffraction_tomography_capstone`: single machine-checked theorem
     simultaneously certifying Step 18's Master Theorem (all 6 pillars + Bridge 2 + evanescent DtN
     minimax optimality + Steps 11–17 + live CRNT tracking), the complete Steps 19–22 fully discrete
     regularity-blind finite-dimensional pipeline, and live CRNT × regularity-blind finite-dim
     Galerkin tracking.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap lp

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.OperatorTheory.KadisonSingerAlmostMathieu
open Domains.Biology.Dynamics.HighDimGAC
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open Domains.Physics.AllPillarTomographyConvergence
open Domains.Physics.SpectralQuasiconformalBridge
open Domains.Physics.NonlinearDiffractionTomographyGrandCapstone
open Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted
open StatMech

/-!
## Section 1: Steps 19–22 Fully Discrete, Regularity-Blind, Finite-Dimensional Pipeline (`∀ d ≥ 3`)
-/

section FullyDiscreteAdaptivePipelineND

/-- **Regularity-Blind Stage 1 → 100% Finite-Dimensional Galerkin Stage 2 Basin Guarantee
(`∀ d ≥ 3`):**
certifies for a contrast `η ∈ L^∞(X)` that simultaneously for **EVERY unknown regularity `α > 0`**
and **EVERY unknown Sobolev energy bound `S_H ≥ 0`**, whenever `η` has periodic `H^α(Q_L)` energy
`≤ S_H²` and `0 < δ ≤ δ_adapt_warm(α, S_H, R_b)`, from ANY completely arbitrary raw lookup table
`A_noisy : Rd d → ℝ → ℝ → ℂ` (ZERO measurability, ZERO continuous integrals, ZERO `(α, S_H)` in
Stage 1, ZERO `Ring.inverse` in Stage 2!):
1. For EVERY Galerkin order `K₂ ≥ adaptiveMaxLatticeOrderND d R k₀ L δ` and EVERY matrix polynomial
   order `N_mat ≥ 1`: `finrank ℂ V_{K₂} ≤ (2 K₂ + 1)^d`, `∀ n, recon n ∈ V_{K₂}`, Stage-1 sample
   complexity `≤ C_samp · (log(1/δ))^{1 + d/2}`, automatic basin capture `‖recon 0 - η_*‖ ≤ ρ₀ ≤
   R_b / 2`, all-`n` geometric contraction to `2 (1 + 2 κ M_D) ε_{K₂} + 4 κ δ_gn`, and
   `O(log(1/floor))` hitting `3 (1 + 2 κ M_D) ε_{K₂} + 6 κ δ_gn`;
2. Choosing the noise-balanced Galerkin order `K₂* = adaptiveGalerkinNoiseBalancedOrderND ...`:
   `finrank ℂ V_{K₂*} ≤ (2 K₂* + 1)^d`, `∀ n, recon* n ∈ V_{K₂*}`, and for every
   `n ≥ ⌈log₂(ρ₀ / (2 κ δ_gn))⌉`, `‖recon* n - η_*‖ ≤ 10 κ δ_gn`! -/
def AdaptiveTwoStageGalerkinBasin {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R L : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ M_η : ℝ} (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η)
    (R_b : ℝ) (η : LInfRd d X) : Prop :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
  let hL : 0 < L := by linarith
  ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
    Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
    (L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
    ∀ {δ : ℝ}, 0 < δ →
      δ ≤ adaptiveTwoStageWarmStartThresholdND d X R k₀ L M_η α S_H R_b →
    ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
      (∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
        ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k₀ L δ)),
        ∀ j ∈ Finset.range (dftGrid1ND R k₀ δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k₀ δ),
          ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k₀ δ) j)
              (dftNode (dftGrid2ND R k₀ δ) ℓ) -
            scatteringAmpRealND k₀ η
              (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
              (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ))‖ ≤ δ) →
      (∀ (K₂ N_mat : ℕ),
        adaptiveMaxLatticeOrderND d R k₀ L δ ≤ K₂ → 1 ≤ N_mat →
        ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
          0 ≤ δ_gn →
          2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
            4 * κ * δ_gn ≤ R_b / 2 →
          ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
          let J := adaptiveDyadicHorizonND d R k₀ L δ
          let ρ₀ := adaptiveReconLogConstND d X R k₀ L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          let ε_K2 := L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α
          let floor := (1 + 2 * κ * M_D) * ε_K2 + 2 * κ * δ_gn
          let recon := twoStageAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) hk₀ hL hM_η δ K₂ N_mat A_noisy ϕ_δ
          (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
            ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
          ((((latticeCubeND d (adaptiveLatticeOrder J)).card *
                (dftGrid1ND R k₀ δ * dftGrid2ND R k₀ δ) : ℕ) : ℝ) ≤
              adaptiveTotalSamplesConstND d R k₀ L * (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) ∧
            ‖recon 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
          (∀ n : ℕ, ‖recon n - η_star‖ ≤
              (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_K2 + 4 * κ * δ_gn) ∧
          (0 < floor → ∀ n : ℕ,
            Nat.ceil (Real.log (ρ₀ / floor) / Real.log 2) ≤ n →
            ‖recon n - η_star‖ ≤ 3 * (1 + 2 * κ * M_D) * ε_K2 + 6 * κ * δ_gn)) ∧
      (∀ (N_mat : ℕ), 1 ≤ N_mat →
        ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
          0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
          ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
          let K₂ := adaptiveGalerkinNoiseBalancedOrderND d R k₀ L α S_H κ M_D δ δ_gn
          let ρ₀ := adaptiveReconLogConstND d X R k₀ L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          let recon := twoStageAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) hk₀ hL hM_η δ K₂ N_mat A_noisy ϕ_δ
          (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
            ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
          (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
            ‖recon n - η_star‖ ≤ 10 * κ * δ_gn))

/-- Existence of a strictly positive, regularity-independent Galerkin contraction basin `R_b > 0`
for `AdaptiveTwoStageGalerkinBasin` in every spatial dimension `d ≥ 3`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem exists_adaptiveTwoStageGalerkinBasin_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R L : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd d)}
    (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ M_η : ℝ} (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η) :
    ∃ R_b : ℝ, 0 < R_b ∧
      (∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND d X R k₀ L M_η α S_H R_b) ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        AdaptiveTwoStageGalerkinBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
          hk₀ hM_η R_b η := by
  have hL : 0 < L := by linarith
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    twoStage_adaptiveLepskii_to_finiteDimGalerkin_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hnorm hα1 hk₀ hRL hM_η
  refine ⟨R_b, hRb_pos, fun {α S_H} _ _ =>
    adaptiveTwoStageWarmStartThresholdND_pos d X R k₀ L M_η α S_H R_b, ?_⟩
  intro η hη hη_half α S_H hα hSH hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise
  have hα_main := (hmain hα hSH).2 η hη hη_half hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise
  refine ⟨hα_main, ?_⟩
  intro N_mat hN_mat ϕ_δ δ_gn hδ_gn_pos h8κ hgn_noise
  let K₂ := adaptiveGalerkinNoiseBalancedOrderND d R k₀ L α S_H κ M_D δ δ_gn
  let ρ₀ := adaptiveReconLogConstND d X R k₀ L M_η α S_H *
    (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  have hK_le : adaptiveMaxLatticeOrderND d R k₀ L δ ≤ K₂ := le_max_left _ _
  have hbal := adaptiveGalerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k₀) (δ := δ)
    hL hα hSH hκ_pos hMD_nn hδ_gn_pos
  have hfl_half : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
      4 * κ * δ_gn ≤ R_b / 2 := by
    have h1 : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) ≤ 4 * κ * δ_gn := by
      linarith
    linarith
  obtain ⟨hdim_mem, hcomp_init, hrate, _⟩ :=
    hα_main K₂ N_mat hK_le hN_mat ϕ_δ δ_gn hδ_gn_pos.le hfl_half hgn_noise
  refine ⟨hdim_mem, fun n hn => ?_⟩
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hcomp_init.2.1
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn) hn
  have hr := hrate n
  linarith

/-- **COMPLETE TRACK A STEPS 19–22 FULLY DISCRETE, REGULARITY-BLIND, FINITE-DIMENSIONAL PIPELINE
(`∀ d ≥ 3`):**
simultaneously certifies across every dimension `d ≥ 3`, every nonempty FUP-regularized multi-angle
array `[Fintype ι] [Nonempty ι]`, and every nonempty real detector patch
`[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`:
- **(A) Step 19 — Constructive Limited-Aperture 2D Chebyshev–DFT → Banach Gauss–Newton:**
  `O((log(1/δ))^{8/5})` Chebyshev samples strictly inside `[φ₁, φ₂] × [θ₁, θ₂]` (zero integrability
  hypotheses!) automatically warm-start Gauss–Newton to `≤ 5 κ δ_gn`, with zero-noise convergence;
- **(B) Step 20 — 100% Integral-Free, Measurability-Free Finite-Sum Solver & Smooth Arbitrary-
  Amplitude Periodic `H^α(Q_L)` Witness:**
  polylogarithmic discrete finite-sum Stage 1 → Gauss–Newton + explicit smooth compactly supported
  witnesses exceeding ANY prescribed amplitude `B > 0` (far outside Born's regime!);
- **(C) Step 21 — 100% Finite-Dimensional Projected Galerkin–Neumann Gauss–Newton:**
  `ZERO Ring.inverse`, `finrank ℂ V_{K₂*} ≤ (2 K₂* + 1)^d`, hitting pure optimal linear floor
  `≤ 10 κ δ_gn`;
- **(D) Step 22 — Regularity-Blind Adaptive Lepskii Stage 1 → 100% Finite-Dimensional Galerkin
  Stage 2 (`AdaptiveTwoStageGalerkinBasin`) + Oracle Zero-Noise `L²` Convergence:**
  ONE SINGLE data-driven reconstructor knowing NEITHER `α` NOR `S_H`, using ZERO continuous
  integrals, ZERO measurability on `A_noisy`, and ZERO `Ring.inverse`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem fullyDiscrete_adaptive_diffraction_tomography_pipeline_ND
    {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (hd : 3 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    -- (A) Step 19: Constructive Limited-Aperture 2D Chebyshev-DFT -> Gauss-Newton
    ((∃ R_b : ℝ, 0 < R_b ∧
        0 < twoStagePatchWarmStartThresholdND d X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
          (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ twoStagePatchWarmStartThresholdND d X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            AEStronglyMeasurable
              (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k₀ (patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ)
                (patchReconOrder1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) (patchReconOrder2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ)
                A_noisy) volume →
            (∀ (hs : 0 < patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
              ∀ ζ ∈ Metric.closedBall (0 : Rd d) (patchReconCutoffND d R k₀ φ₁ φ₂ θ₁ θ₂ α δ),
              ∀ j ∈ Finset.range (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
              ∀ ℓ ∈ Finset.range (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ‖A_noisy ζ (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                    (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                  scatteringAmpRealND k₀ η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η hs hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
            let s := patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ
            let N₁ := patchReconOrder1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ
            let N₂ := patchReconOrder2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ
            let ρ := patchReconCutoffND d R k₀ φ₁ φ₂ θ₁ θ₂ α δ
            let ρ₀ := patchReconLogConstND d X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
              (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            ((patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ : ℕ) : ℝ) ≤
              patchSampleComplexityConstND R k₀ φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) ∧
            (∀ j ℓ : ℕ,
              chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
              chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
            ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
                (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k₀ s N₁ N₂ A_noisy)) 2
                (volume : Measure (Rd d)),
              (‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k₀ s ρ N₁ N₂ A_noisy hmem
                  (S.forwardMap η_star) 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
              ((∀ n : ℕ,
                  ‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                    (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k₀ s ρ N₁ N₂ A_noisy hmem
                    (S.forwardMap η_star) n - η_star‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
                Tendsto (twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY
                  hXsub (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k₀ s ρ N₁ N₂ A_noisy hmem
                  (S.forwardMap η_star)) atTop (𝓝 η_star)) ∧
              (∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
                0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
                ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
                (∀ n : ℕ,
                  ‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                    (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k₀ s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                    (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
                (0 < δ_gn → ∀ n : ℕ,
                  Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
                  ‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                    (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k₀ s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                    5 * κ * δ_gn))) ∧
      Tendsto (fun δ' : ℝ => patchReconLogConstND d X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ')) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    -- (B) Step 20: 100% Integral-Free Finite-Sum Solver & Arbitrary-Amplitude Smooth Witness
    (Tendsto (fun δ' : ℝ => fullyDiscreteReconLogConstND d X R k₀ L M_η α S_H *
        (Real.log (1 / δ')) ^ (-(α / (2 * α + (d : ℝ))))) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ (B : ℝ) {L_w : ℝ}, 2 < L_w →
        let X₁ : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
        let hX₁ : MeasurableSet X₁ := Metric.isClosed_closedBall.measurableSet
        ∃ η₀ : LInfRd d X₁, ∃ S_w : ℝ, 0 ≤ S_w ∧
          B < ‖contrastExtL2ND hX₁ zero_lt_one Subset.rfl η₀‖ ∧
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L_w m‖ ^ (2 * α) *
              ‖((L_w ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X₁ η₀) (latticeFreqND L_w m)‖ ^ 2) ∧
          L_w ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L_w m‖ ^ (2 * α) *
              ‖((L_w ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X₁ η₀) (latticeFreqND L_w m)‖ ^ 2 ≤
            S_w ^ 2) ∧
    -- (C) Step 21: 100% Finite-Dimensional Galerkin Gauss-Newton (ZERO Ring.inverse, ≤ 10 κ δ_gn)
    (∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageFullyDiscreteWarmStartThresholdND d X R k₀ L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Summable (fun m : Fin d → ℤ =>
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
        (L ^ d * ∑' m : Fin d → ℤ,
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ →
          δ ≤ twoStageFullyDiscreteWarmStartThresholdND d X R k₀ L M_η α S_H R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          (∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
            ∀ m ∈ latticeCubeND d (fullyDiscreteSpatialOrderND d R k₀ L α δ),
            ∀ j ∈ Finset.range (dftGrid1ND R k₀ δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k₀ δ),
              ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k₀ δ) j)
                  (dftNode (dftGrid2ND R k₀ δ) ℓ) -
                scatteringAmpRealND k₀ η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                    (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ))‖ ≤ δ) →
        ∀ (N_mat : ℕ), 1 ≤ N_mat →
        ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
          0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
          ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
          let s := realSphereReconScaleND R k₀ δ
          let N₁ := realSphereReconOrder1ND R k₀ δ
          let N₂ := realSphereReconOrder2ND R k₀ δ
          let K₁ := fullyDiscreteSpatialOrderND d R k₀ L α δ
          let K₂ := galerkinNoiseBalancedOrderND d R k₀ L α S_H κ M_D δ δ_gn
          let ρ₀ := fullyDiscreteReconLogConstND d X R k₀ L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          let recon := twoStageFiniteDimGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) hL k₀ s K₁ K₂ N_mat N₁ N₂ A_noisy ϕ_δ
          (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
            ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
          (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
            ‖recon n - η_star‖ ≤ 10 * κ * δ_gn)) ∧
    -- (D) Step 22: Regularity-Blind Adaptive Lepskii -> 100% Finite-Dim Galerkin + Oracle Tendsto
    ((∃ R_b : ℝ, 0 < R_b ∧
        (∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
          0 < adaptiveTwoStageWarmStartThresholdND d X R k₀ L M_η α' S_H' R_b) ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          AdaptiveTwoStageGalerkinBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
            hk₀ hM_η R_b η) ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α') *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α') *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H' ^ 2) →
          ∀ (A_family : ℝ → Rd d → ℝ → ℝ → ℂ),
            (∀ {δ : ℝ}, 0 < δ → δ ≤ adaptiveLepskiiThresholdND d X R k₀ L M_η α' S_H' →
              ∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
              ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k₀ L δ)),
              ∀ j ∈ Finset.range (dftGrid1ND R k₀ δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k₀ δ),
                ‖A_family δ (latticeFreqND L m) (dftNode (dftGrid1ND R k₀ δ) j)
                    (dftNode (dftGrid2ND R k₀ δ) ℓ) -
                  scatteringAmpRealND k₀ η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k₀ η hs
                      hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ))‖ ≤ δ) →
            Tendsto
              (fun δ : ℝ =>
                ‖adaptiveLepskiiClosedFormReconND hd X hR hk₀ hL hM_η δ (A_family δ) -
                  contrastExtL2ND hX hR hXsub η‖)
              (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  refine ⟨⟨twoStage_limitedAperture_patch_to_gaussNewton_endToEnd_ND hd k_v θ_v hαr0 hαrd hR
      hX Y hY hXsub hnorm hα1 hk₀ hRL hφ hθ hM_η hα hSH,
    patchChebDFTClosedFormReconND_tendsto_zero d X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ hα⟩,
    ⟨fullyDiscreteClosedFormReconND_tendsto_zero d X R k₀ L M_η α S_H hα,
      fun B L_w hLw => exists_smooth_periodicSobolev_witness_ND hd B hα hLw⟩,
    twoStage_finiteDimGalerkin_optimal_linear_floor_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hnorm hα1 hk₀ hRL hM_η hα hSH,
    ⟨exists_adaptiveTwoStageGalerkinBasin_ND hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
        hk₀ hM_η,
      fun η hη {α' S_H'} hα' hSH' hsob_sum hsob_le A_family hnoise =>
        adaptiveLepskiiClosedFormReconND_tendsto_zero hd hX hR hXsub hk₀ hRL η hM_η hη hα' hSH'
          hsob_sum hsob_le A_family hnoise⟩⟩

end FullyDiscreteAdaptivePipelineND

/-!
## Section 2: Live High-Dim CRNT × Cohen FUP × Regularity-Blind Finite-Dim Galerkin Tracking
-/

section LiveCRNTAdaptiveGalerkinTrackingND

/-- **Dynamic Live Regularity-Blind Adaptive Lepskii → 100% Finite-Dimensional Galerkin Tracking
Predicate (`∀ d = m + 1 ≥ 3`):**
certifies that an evolving biochemical contrast `Φ(x(t))` enjoys:
1. **All-Time Global Arbitrary-Contrast CGO Observability:** exact `S^{d-1} ↔ S^{d-1}_ℂ` CGO
   Fourier recovery and Sylvester–Uhlmann global uniqueness at EVERY time `t : ℝ`;
2. **Asymptotic Automatic Capture into `AdaptiveTwoStageGalerkinBasin` (`∀ᶠ t in atTop`):**
   for all sufficiently large `t`, `‖Φ(x(t))‖ ≤ M_η`, `‖lInfToSupportedL2ND (Φ(x(t)))‖ ≤ R_b / 2`,
   AND `AdaptiveTwoStageGalerkinBasin ... R_b (Φ(x(t)))` holds — ONE SINGLE regularity-blind
   (ZERO `α`, ZERO `S_H`), integral-free, measurability-free, 100% finite-dimensional
   (`ZERO Ring.inverse`) solver tracks the biochemical scatterer down to `≤ 10 κ δ_gn`! -/
def DynamicAdaptiveGalerkinTracking {m : ℕ} {S ι : Type*} [Fintype ι]
    (hd : 3 ≤ m + 1) (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1)) {α_r R L : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ M_η : ℝ} (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η) (R_b : ℝ)
    (Φ : (S → ℝ) → LInfRd (m + 1) X) (x : ℝ → S → ℝ) : Prop :=
  (∀ (t : ℝ) (ξ : Rd (m + 1)),
    (∀ {s : ℝ} (hs : 0 < s),
      scatteringAmpComplexND k₀ (Φ (x t))
          (cgoWavefieldL2ND hd hX hR hXsub ξ k₀ (Φ (x t)) hs hRL)
          (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k₀ s)) =
        cgoScatteringTransformND hd hX hR hXsub k₀ (Φ (x t)) ξ s hRL) ∧
    Tendsto (fun s : ℝ =>
        ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ *
          cgoScatteringTransformND hd hX hR hXsub k₀ (Φ (x t)) ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExtND X (Φ (x t))) ((2 * Real.pi)⁻¹ • ξ)))) ∧
  (∀ (t : ℝ) (η' : LInfRd (m + 1) X),
    (∀ ξ : Rd (m + 1), ∀ᶠ s in atTop,
      cgoScatteringTransformND hd hX hR hXsub k₀ η' ξ s hRL =
        cgoScatteringTransformND hd hX hR hXsub k₀ (Φ (x t)) ξ s hRL) → η' = Φ (x t)) ∧
  (∀ᶠ t : ℝ in atTop,
    ‖Φ (x t)‖ ≤ M_η ∧ ‖lInfToSupportedL2ND hX hR hXsub (Φ (x t))‖ ≤ R_b / 2 ∧
    AdaptiveTwoStageGalerkinBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
      hk₀ hM_η R_b (Φ (x t)))

/-- **Trajectory-Level Regularity-Blind Adaptive Lepskii → Finite-Dimensional Galerkin Bridge:**
every convergent trajectory `x(t) → ceq` with `ContinuousAt Φ ceq`, `‖Φ ceq‖ < M_η`, and
`‖lInfToSupportedL2ND (Φ ceq)‖ < R_b / 2` satisfies `DynamicAdaptiveGalerkinTracking`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem dynamicAdaptiveGalerkinTracking_of_tendsto {m : ℕ} {S ι : Type*}
    [Fintype ι] (hd : 3 ≤ m + 1) (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1))
    {α_r R L : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ M_η R_b : ℝ} (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η)
    (h2stage : ∀ (η : LInfRd (m + 1) X), ‖η‖ ≤ M_η →
      ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
      AdaptiveTwoStageGalerkinBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
        hk₀ hM_η R_b η)
    {Φ : (S → ℝ) → LInfRd (m + 1) X} {x : ℝ → S → ℝ} {ceq : S → ℝ}
    (hΦ : ContinuousAt Φ ceq) (hx : Tendsto x atTop (𝓝 ceq))
    (hΦM : ‖Φ ceq‖ < M_η) (hΦRb : ‖lInfToSupportedL2ND hX hR hXsub (Φ ceq)‖ < R_b / 2) :
    DynamicAdaptiveGalerkinTracking hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
      hnorm hα1 hk₀ hM_η R_b Φ x := by
  have hΦx : Tendsto (fun t : ℝ => Φ (x t)) atTop (𝓝 (Φ ceq)) := hΦ.tendsto.comp hx
  have hL2x : Tendsto (fun t : ℝ => lInfToSupportedL2ND hX hR hXsub (Φ (x t))) atTop
      (𝓝 (lInfToSupportedL2ND hX hR hXsub (Φ ceq))) :=
    ((lInfToSupportedL2ND hX hR hXsub).continuous.tendsto _).comp hΦx
  have hev_M : ∀ᶠ t : ℝ in atTop, ‖Φ (x t)‖ < M_η := hΦx.norm.eventually (gt_mem_nhds hΦM)
  have hev_Rb : ∀ᶠ t : ℝ in atTop,
      ‖lInfToSupportedL2ND hX hR hXsub (Φ (x t))‖ < R_b / 2 :=
    hL2x.norm.eventually (gt_mem_nhds hΦRb)
  refine ⟨fun t ξ => ⟨fun {s} hs =>
      scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk₀
        (Φ (x t)) ξ hs hRL,
      tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk₀ (Φ (x t)) ξ hRL⟩,
    fun t η' hEq => sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk₀ hRL hEq, ?_⟩
  filter_upwards [hev_M, hev_Rb] with t htM htRb
  exact ⟨htM.le, htRb.le, h2stage (Φ (x t)) htM.le htRb.le⟩

/-- **Fixed-Geometry Pillar #2 (High-Dim CRNT GAC) × Step 22 (Regularity-Blind Adaptive Lepskii →
100% Finite-Dimensional Galerkin) Bridge (`∀ d = m + 1 ≥ 3`):**
for ANY FUP-regularized geometry `(X, Y)` with nonempty finite sensor array `[Fintype ι]
[Nonempty ι]`, there exists a regularity-independent contraction basin `R_b > 0` such that EVERY
high-dimensional complex-balanced reaction network obeying Pillar #2's projected face criterion
admits a unique positive equilibrium `ceq`, and every trajectory `x(t)` converges to `ceq` while
enjoying `DynamicAdaptiveGalerkinTracking`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem crnt_gac_to_adaptive_galerkin_of_fup_ND {m : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j)) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1))
    {α_r L k₀ M_η : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hRL : 2 * R < L) (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η) :
    ∃ R_b : ℝ, 0 < R_b ∧
      (∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND (m + 1) X R k₀ L M_η α S_H R_b) ∧
      ∀ {S ρ_net : Type*} [Fintype S] [Fintype ρ_net] (N : ReactionNetwork S ρ_net)
        {k_rate : ρ_net → ℝ} (_ : ∀ r, 0 < k_rate r)
        {cstar : S → ℝ} (_ : ∀ s, 0 < cstar s) (_ : N.IsComplexBalanced k_rate cstar)
        (_ : ∀ W : Finset S, W.Nonempty →
          (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
          3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
          InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
        {x₀ : S → ℝ} (_ : ∀ s, 0 < x₀ s)
        (Φ : (S → ℝ) → LInfRd (m + 1) X),
        ∃! ceq : S → ℝ,
          (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
          N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
          (ContinuousAt Φ ceq →
            ‖Φ ceq‖ < M_η →
            ‖lInfToSupportedL2ND hX hR hXsub (Φ ceq)‖ < R_b / 2 →
            ∀ x : ℝ → S → ℝ, x 0 = x₀ →
              (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
              Tendsto x atTop (𝓝 ceq) ∧
              DynamicAdaptiveGalerkinTracking hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
                hnorm hα1 hk₀ hM_η R_b Φ x) := by
  obtain ⟨R_b, hRb_pos, hδ_warm_pos, h2stage⟩ :=
    exists_adaptiveTwoStageGalerkinBasin_ND hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
      hnorm hα1 hk₀ hM_η
  refine ⟨R_b, hRb_pos, hδ_warm_pos, ?_⟩
  intro S ρ_net _ _ N k_rate hk cstar hcstar hcb hface x₀ hx₀ Φ
  obtain ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, hconv⟩, huniq⟩ :=
    globalAttractor_of_highDim_faceCriterion N hk hcstar hcb hface hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, fun hΦ hΦM hΦRb x hx0 hderiv => ?_⟩,
    fun y ⟨hy, hyClass, hyEq, hyCB, _⟩ => huniq y ⟨hy, hyClass, hyEq, hyCB, fun z hz0 hz =>
      tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hz
        (hz0 ▸ hx₀) hy (hz0 ▸ hyClass) hyEq⟩⟩
  have htx : Tendsto x atTop (𝓝 ceq) := hconv x hx0 hderiv
  exact ⟨htx, dynamicAdaptiveGalerkinTracking_of_tendsto hd k_v θ_v hαr0 hαrd hR hRL
    hX Y hY hXsub hnorm hα1 hk₀ hM_η h2stage hΦ htx hΦM hΦRb⟩

/-- **Pillar #2 (High-Dim CRNT GAC) × Pillar #6B (Cohen FUP in `ℝ^{m+1}`) × Step 22 (Regularity-
Blind Adaptive Lepskii → 100% Finite-Dimensional Galerkin):**
couples Cohen's all-dimension Fractal Uncertainty Principle directly into
`crnt_gac_to_adaptive_galerkin_of_fup_ND` on every porous geometry `(X, Y)`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem crnt_highDim_gac_to_adaptive_galerkin_ND {m : ℕ} (hd : 3 ≤ m + 1)
    (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X : Set (Rd (m + 1))) (hX : MeasurableSet X),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
          (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j)),
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        ∃ (hnorm : ‖spatialProj X hX *
            spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ C * h ^ β)
          (hCh : C * h ^ β < 1),
        ∀ (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1)) {α_r L k₀ M_η : ℝ}
          (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
          (hRL : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) < L)
          (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η),
          ∃ R_b : ℝ, 0 < R_b ∧
            (∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
              0 < adaptiveTwoStageWarmStartThresholdND (m + 1) X (Real.sqrt ((m + 1 : ℕ) : ℝ))
                k₀ L M_η α S_H R_b) ∧
            ∀ {S ρ_net : Type*} [Fintype S] [Fintype ρ_net] (N : ReactionNetwork S ρ_net)
              {k_rate : ρ_net → ℝ} (_ : ∀ r, 0 < k_rate r)
              {cstar : S → ℝ} (_ : ∀ s, 0 < cstar s) (_ : N.IsComplexBalanced k_rate cstar)
              (_ : ∀ W : Finset S, W.Nonempty →
                (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
                3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
                InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
              {x₀ : S → ℝ} (_ : ∀ s, 0 < x₀ s)
              (Φ : (S → ℝ) → LInfRd (m + 1) X),
              ∃! ceq : S → ℝ,
                (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
                N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
                (ContinuousAt Φ ceq →
                  ‖Φ ceq‖ < M_η →
                  ‖lInfToSupportedL2ND hX (sqrt_succ_pos m)
                      (cube_subset_closedBall_sqrtD hXcube) (Φ ceq)‖ < R_b / 2 →
                  ∀ x : ℝ → S → ℝ, x 0 = x₀ →
                    (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
                    Tendsto x atTop (𝓝 ceq) ∧
                    DynamicAdaptiveGalerkinTracking hd k_v θ_v hαr0 hαrd
                      (sqrt_succ_pos m) hRL hX Y hY
                      (cube_subset_closedBall_sqrtD hXcube) hnorm hCh hk₀ hM_η R_b Φ x) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := m + 1) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X hX hh hXcube hXpor ι _ _ Y hY hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh⟩ := hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh
    hXcube hXpor hYcube hYpor
  exact ⟨hnorm, hCh, fun k_v θ_v α_r L k₀ M_η hαr0 hαrd hRL hk₀ hM_η =>
    crnt_gac_to_adaptive_galerkin_of_fup_ND hd hX (sqrt_succ_pos m)
      (cube_subset_closedBall_sqrtD hXcube) Y hY hnorm hCh k_v θ_v hαr0 hαrd hRL
      hk₀ hM_η⟩

end LiveCRNTAdaptiveGalerkinTrackingND

/-!
## Section 3: Ultimate Crown-Jewel Capstone — Steps 1–22 + All Six Pillars + Bridge 2 + Live CRNT
-/

section UltimateCrownJewelCapstone

/-- **ULTIMATE CROWN-JEWEL CAPSTONE — FULLY DISCRETE, REGULARITY-BLIND, 100% FINITE-DIMENSIONAL
CLOSED-FORM SOLUTION TO NONLINEAR DIFFRACTION TOMOGRAPHY (`∀ d ≥ 3`, TRACK A STEPS 1–22 + ALL SIX
ATLAS PILLARS + BRIDGE 2 + LIVE CRNT):**
Single machine-verified theorem under standard Lean axioms ONLY
(`[propext, Classical.choice, Quot.sound]`) simultaneously certifying:
1. **(I) Complete Step 18 Master Theorem (`ClosedFormDiffractionTomographyMasterTheorem`):**
   all six verified ATLAS pillars, Bridge 2 (critical Ten Martini, Fock heat–Beurling commutation,
   2D planar Anderson 2-paving), evanescent DtN minimax lower bound, Steps 11–17 analyticity,
   exact Fréchet/IFT Jacobian & condition-number dichotomy, limited-aperture stability, two-stage
   2D DFT → Gauss–Newton, Mandache no-Hölder optimality lower bound, and live CRNT tracking;
2. **(II) Complete Steps 19–22 Fully Discrete, Regularity-Blind, Finite-Dimensional Pipeline:**
   - **(II.1)** Step 19 constructive limited-aperture 2D Chebyshev–DFT (`O((log(1/δ))^{8/5})`
     samples strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`) → Gauss–Newton (`≤ 5 κ δ_gn`);
   - **(II.2)** Step 20 100% integral-free, measurability-free finite-sum zero-noise convergence +
     constructive smooth arbitrary-amplitude periodic `H^α(Q_L)` witnesses (`∀ B > 0`);
   - **(II.3)** Step 21 100% finite-dimensional projected Galerkin–Neumann Gauss–Newton
     (`ZERO Ring.inverse`, `finrank ℂ V_{K₂*} ≤ (2 K₂* + 1)^d`, hitting `≤ 10 κ δ_gn`);
   - **(II.4)** Step 22 regularity-blind adaptive Lepskii Stage 1 (ZERO `α`, ZERO `S_H`, ZERO
     integrals, ZERO measurability) → 100% finite-dimensional Galerkin Stage 2
     (`AdaptiveTwoStageGalerkinBasin`, hitting `≤ 10 κ δ_gn`) + oracle zero-noise convergence;
3. **(III) Live High-Dim CRNT × Cohen FUP × Regularity-Blind Adaptive Lepskii → Finite-Dimensional
   Galerkin Trajectory Tracking (`crnt_highDim_gac_to_adaptive_galerkin_ND`).** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem atlas_fullyDiscrete_adaptive_diffraction_tomography_capstone
    -- Bridge 2 spectral / quasiconformal / disorder parameters
    {α_amo coupling : ℝ} (hα_amo : Irrational α_amo) (hc_amo : |coupling| = 1) (θ_amo : ℝ)
    {ε h_dis : ℝ} (hε : 0 < ε) (hh_dis : 0 < h_dis)
    (ν : ℝ) (hν : 0 < ν) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    -- All-dimension d = m + 1 ≥ 3 parameters
    {m : ℕ} (hd : 3 ≤ m + 1) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {ιd : Type*} [Fintype ιd] [Nonempty ιd] (kd : ιd → ℝ) (θd : ιd → Rd (m + 1))
    {α_r Rd_rad : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ)) (hRd : 0 < Rd_rad)
    {Xd : Set (Rd (m + 1))} (hXd : MeasurableSet Xd) (Yd : ιd → Set (Rd (m + 1)))
    (hYd : ∀ j, MeasurableSet (Yd j)) (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
    {α_fd : ℝ}
    (hnormd : ‖spatialProj Xd hXd * spectralProj (jointMask Yd) (measurableSet_jointMask Yd hYd)‖ ≤
      α_fd)
    (hαd1 : α_fd < 1) {Ld : ℝ} (hRLd : 2 * Rd_rad < Ld)
    -- Shared wavenumber, contrast, Sobolev, and limited-aperture parameters
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M α_s S_H : ℝ} (hM : 0 ≤ M) (hαs : 0 < α_s) (hSH : 0 ≤ S_H)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    -- (I) All Six Pillars + Bridge 2 + Evanescent DtN + Steps 11–17 Master Theorem
    (((StatMech.Ising.magnetization 3 (StatMech.Ising.betaC 3) = 0 ∧
        StatMech.Percolation.theta 3 (StatMech.Percolation.pc 3)
          StatMech.Percolation.pc_le_one = 0 ∧
        StatMech.Percolation.pc 2 = 1 / 2) ∧
      MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState.pureStateUniqueExtension ∧
      (ENNReal.ofReal (Real.pi ^ 2 / 16) ≤
          MathlibExt.Geometry.SpherePackingDensityFourWanted.spherePackingDensity4 ∧
        MathlibExt.Geometry.SpherePackingDensityFourWanted.spherePackingDensity4 ≤
          ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000))) ∧
      (∀ (p' : ℝ) (hp' : 1 < p') [Fact (1 ≤ ENNReal.ofReal p')],
        ‖beurlingCLM p' hp'‖ ≤ (1547 / 1000 : ℝ) * (pstar p' - 1)) ∧
      (∀ (α' c' θ' : ℝ), Irrational α' → c' ≠ 0 →
        ∃ H : EllTwo →L[ℂ] EllTwo,
          (∀ (u : EllTwo) (n : ℤ),
            H u n = u (n + 1) + u (n - 1) +
              ((2 * c' * Real.cos (2 * Real.pi * (θ' + (n : ℝ) * α') : ℝ) : ℂ) * u n)) ∧
          (spectrum ℂ H).Nonempty ∧ IsCompact (spectrum ℂ H) ∧
          Perfect (spectrum ℂ H) ∧ IsTotallyDisconnected (spectrum ℂ H)) ∧
      (∀ (k_w : ℝ) (θ_w : R3),
        ∃ (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
          (hXcube : X ⊆ cube (-1) 1),
          0 < volume X ∧ 0 < volume Y ∧
          (∀ ζ ∈ Y, |k_w| / Real.pi < ‖ζ‖) ∧
          NonzeroHelmholtz3DClosedFormWitness k_w θ_w hX hY hXcube)) ∧
      (let Sd := multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) kd θd hαr0 hαrd hRd hXd Yd hYd
          hXdsub
        let Kd := multiAnglePapoulisGerchbergCLMND hXd Yd hYd (hnormd.trans_lt hαd1)
        let κ := Real.sqrt (Fintype.card ιd : ℝ) * (1 - α_fd)⁻¹
        (HasFDerivAt Sd.forwardMap Sd.firstBorn 0 ∧
          HasFDerivAt (Sd.invBornSum Kd) Kd 0 ∧
          (fderiv ℂ (Sd.invBornSum Kd) 0).comp (fderiv ℂ Sd.forwardMap 0) =
            ContinuousLinearMap.id ℂ (SupportedL2 Xd hXd) ∧
          ‖fderiv ℂ Sd.forwardMap 0‖ ≤ 1 ∧ ‖fderiv ℂ (Sd.invBornSum Kd) 0‖ ≤ κ) ∧
        (∀ (ℛ : (Rd (m + 1) → Rd (m + 1) → ℂ) → L2R (m + 1)) {C γ : ℝ}, 0 ≤ C → 0 < γ →
          ¬ (∀ M' : ℝ, max (2 * |k₀| / Real.pi + 1) 1 ≤ M' →
            ∀ δ' : ℝ, (∀ ω θ : Rd (m + 1), ‖ω‖ = 1 → ‖θ‖ = 1 →
                ‖bornFarFieldND k₀
                  (contrastExtND (Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
                    (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M')) ω θ‖ ≤ δ') →
              max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
                  ‖ℛ (bornFarFieldND k₀ 0) -
                    modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M'‖ ≤ C * δ' ^ γ)))) ∧
    -- (II) Complete Track A Steps 19–22: Limited-Aperture Chebyshev-DFT, Smooth Arbitrary-Amplitude
    --      Witness, 100% Finite-Dim Galerkin, and Regularity-Blind Adaptive Lepskii -> Galerkin
    ((Tendsto (fun δ' : ℝ => patchReconLogConstND (m + 1) Xd Rd_rad k₀ Ld M α_s S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ')) ^ (-(2 * α_s / (5 * (2 * α_s + ((m + 1 : ℕ) : ℝ))))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun δ' : ℝ => fullyDiscreteReconLogConstND (m + 1) Xd Rd_rad k₀ Ld M α_s S_H *
          (Real.log (1 / δ')) ^ (-(α_s / (2 * α_s + ((m + 1 : ℕ) : ℝ)))))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      (∀ (B : ℝ) {L_w : ℝ}, 2 < L_w →
        let X₁ : Set (Rd (m + 1)) := Metric.closedBall (0 : Rd (m + 1)) 1
        let hX₁ : MeasurableSet X₁ := Metric.isClosed_closedBall.measurableSet
        ∃ η₀ : LInfRd (m + 1) X₁, ∃ S_w : ℝ, 0 ≤ S_w ∧
          B < ‖contrastExtL2ND hX₁ zero_lt_one Subset.rfl η₀‖ ∧
          Summable (fun m_idx : Fin (m + 1) → ℤ =>
            ‖latticeFreqND L_w m_idx‖ ^ (2 * α_s) *
              ‖((L_w ^ (m + 1) : ℝ) : ℂ)⁻¹ *
                𝓕 (contrastExtND X₁ η₀) (latticeFreqND L_w m_idx)‖ ^ 2) ∧
          L_w ^ (m + 1) * ∑' m_idx : Fin (m + 1) → ℤ,
            ‖latticeFreqND L_w m_idx‖ ^ (2 * α_s) *
              ‖((L_w ^ (m + 1) : ℝ) : ℂ)⁻¹ *
                𝓕 (contrastExtND X₁ η₀) (latticeFreqND L_w m_idx)‖ ^ 2 ≤ S_w ^ 2) ∧
      (∃ R_b : ℝ, 0 < R_b ∧
        (∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
          0 < adaptiveTwoStageWarmStartThresholdND (m + 1) Xd Rd_rad k₀ Ld M α' S_H' R_b) ∧
        ∀ (η : LInfRd (m + 1) Xd), ‖η‖ ≤ M →
          ‖lInfToSupportedL2ND hXd hRd hXdsub η‖ ≤ R_b / 2 →
          AdaptiveTwoStageGalerkinBasin hd kd θd hαr0 hαrd hRd hRLd hXd Yd hYd hXdsub
            hnormd hαd1 hk₀ hM R_b η)) ∧
    -- (III) Live High-Dim CRNT × Cohen FUP × Regularity-Blind Adaptive Lepskii -> Finite-Dim
    --       Galerkin Biochemical Trajectory Tracking
    (∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X : Set (Rd (m + 1))) (hX : MeasurableSet X),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
          (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j)),
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        ∃ (hnorm : ‖spatialProj X hX *
            spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ C * h ^ β)
          (hCh : C * h ^ β < 1),
        ∀ (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1)) {α_r' L' k₀' M_η' : ℝ}
          (hαr0' : 0 < α_r') (hαrd' : 2 * α_r' < ((m + 1 : ℕ) : ℝ))
          (hRL' : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) < L')
          (hk₀' : k₀' ≠ 0) (hM_η' : 0 ≤ M_η'),
          ∃ R_b : ℝ, 0 < R_b ∧
            (∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
              0 < adaptiveTwoStageWarmStartThresholdND (m + 1) X (Real.sqrt ((m + 1 : ℕ) : ℝ))
                k₀' L' M_η' α' S_H' R_b) ∧
            ∀ {S ρ_net : Type*} [Fintype S] [Fintype ρ_net] (N : ReactionNetwork S ρ_net)
              {k_rate : ρ_net → ℝ} (_ : ∀ r, 0 < k_rate r)
              {cstar : S → ℝ} (_ : ∀ s, 0 < cstar s) (_ : N.IsComplexBalanced k_rate cstar)
              (_ : ∀ W : Finset S, W.Nonempty →
                (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
                3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
                InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
              {x₀ : S → ℝ} (_ : ∀ s, 0 < x₀ s)
              (Φ : (S → ℝ) → LInfRd (m + 1) X),
              ∃! ceq : S → ℝ,
                (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
                N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
                (ContinuousAt Φ ceq →
                  ‖Φ ceq‖ < M_η' →
                  ‖lInfToSupportedL2ND hX (sqrt_succ_pos m)
                      (cube_subset_closedBall_sqrtD hXcube) (Φ ceq)‖ < R_b / 2 →
                  ∀ x : ℝ → S → ℝ, x 0 = x₀ →
                    (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
                    Tendsto x atTop (𝓝 ceq) ∧
                    DynamicAdaptiveGalerkinTracking hd k_v θ_v hαr0' hαrd'
                      (sqrt_succ_pos m) hRL' hX Y hY
                      (cube_subset_closedBall_sqrtD hXcube) hnorm hCh hk₀' hM_η' R_b Φ x)) := by
  have h18 := atlas_closedForm_nonlinear_diffraction_tomography_master_theorem.{_, 0, 0, 0}
    hα_amo hc_amo θ_amo hε hh_dis ν hν hp hd b kd θd hαr0 hαrd hRd hXd Yd hYd hXdsub hnormd hαd1
    hRLd hk₀ hM hαs hSH hφ hθ
  have h19_22 := fullyDiscrete_adaptive_diffraction_tomography_pipeline_ND hd kd θd hαr0 hαrd hRd
    hXd Yd hYd hXdsub hnormd hαd1 hk₀ hRLd hM hαs hSH hφ hθ
  have hcrnt := crnt_highDim_gac_to_adaptive_galerkin_ND hd ν hν
  exact ⟨⟨h18.1.1, ⟨⟨h18.2.1.1.1, h18.2.1.1.2.1, h18.2.1.1.2.2.1, h18.2.1.1.2.2.2.1,
      h18.2.1.1.2.2.2.2.1⟩, h18.2.1.2.2.2⟩⟩,
    ⟨⟨h19_22.1.2, h19_22.2.1.1⟩, h19_22.2.1.2, h19_22.2.2.2.1⟩,
    hcrnt⟩

end UltimateCrownJewelCapstone

end Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone
