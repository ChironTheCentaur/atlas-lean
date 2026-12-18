/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Domains.Physics.NonlinearDiffractionTomographyGrandCapstone
public import MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND

/-!
# Master Theorem for the Closed-Form Solution to Nonlinear Diffraction Tomography (`∀ d ≥ 3`)

Track A Central Spine **Step 18**: the crown-jewel `Domains/Physics/` master unification theorem
joining **all six verified ATLAS pillars**, **Bridge 2** (Spectral–Quasiconformal–Fock–Anderson),
**live High-Dimensional CRNT biochemical dynamics**, and the **entire 17-step closed-form
nonlinear diffraction tomography spine** under standard Lean axioms ONLY
(`[propext, Classical.choice, Quot.sound]`).

## Main Results

1. **Complete Track A Steps 11–17 Algorithmic & Analyticity Master Pipeline (`Section 1`):**
   - `TwoStageDFTGaussNewtonBasin`: clean, inspectable specification of the end-to-end two-stage
     closed-form solver for a contrast `η ∈ L^∞(X)` (`O(log(1/δ))` discrete real-sphere 2D DFT
     samples → automatic Gauss–Newton basin capture below `δ_warm > 0` → clean doubly-exponential
     `O((1/2)^{2^n - 1}) → 0` → noisy optimal linear floor `5 κ δ_gn` in `⌈log₂(ρ₀ / (κ δ_gn))⌉`
     closed-form Banach Gauss–Newton steps).
   - `closedForm_diffraction_tomography_complete_algorithmic_pipeline_ND`: unifies in every
     spatial dimension `d ≥ 3`:
     - **(A)** Banach analyticity (`AnalyticAt ℂ`), `C^∞` smoothness (`ContDiffAt ℂ ⊤`), exact
       Fréchet derivative `DΦ(η)`, exact Inverse-Function-Theorem Jacobian `DR(0) ∘ DΦ(0) = id`,
       neighborhood Jacobian left inversion, and the sharp **finite-FUP vs infinite-physical
       condition-number dichotomy** + no-Lipschitz-inverse theorem (Step 11);
     - **(B)** Purely real-sphere `S^{d-1}` global logarithmic stability `O((log(1/δ))^{-γ})`
       both on the **full sphere** (Step 12) and on **any nonempty limited-aperture patch**
       `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` (Step 14) with zero Born smallness;
     - **(C)** Explicit closed-form continuous 2D Fourier real-sphere reconstructor (Step 15);
     - **(D)** End-to-end **two-stage closed-form algorithm** (`TwoStageDFTGaussNewtonBasin`,
       Steps 13, 16, 17) with zero integrability hypotheses on `A_noisy`;
     - **(E)** Sharp Mandache minimax optimality lower bound ruling out any Hölder reconstruction
       from physical `S^{d-1} × S^{d-1}` far-field data (Step 8).
2. **Live High-Dim CRNT × Cohen FUP × Two-Stage 2D DFT → Banach Gauss–Newton Tracking (`Sec. 2`):**
   - `DynamicTwoStageDFTGaussNewtonTracking` & `crnt_highDim_gac_to_twoStage_dft_gaussNewton_ND`:
     couples **Pillar #2** (High-Dim CRNT Global Attractor Conjecture) + **Pillar #6B** (Cohen
     Fractal Uncertainty Principle in `ℝ^{m+1}`) + **Step 17** (Two-Stage 2D DFT → Gauss–Newton)
     so that every positive mass-action trajectory `x(t)` enjoys all-time arbitrary-contrast CGO
     uniqueness and eventually (`∀ᶠ t in atTop`) enters the two-stage `O(log(1/δ))`-sample 2D DFT
     → `O(log(1/δ_gn))`-step Gauss–Newton optimal-linear `5 κ δ_gn` tracking basin!
3. **Crown-Jewel ATLAS Master Theorem (`Section 3`):**
   - `atlas_closedForm_nonlinear_diffraction_tomography_master_theorem`: single machine-checked
     theorem simultaneously certifying the entire six-pillar + Bridge 2 + live CRNT grand capstone
     (`NonlinearDiffractionTomographyGrandCapstone`), the complete Steps 11–17 algorithmic and
     analyticity pipeline, and live CRNT × two-stage 2D DFT → Gauss–Newton tracking.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem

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
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted
open StatMech

/-!
## Section 1: Complete Steps 11–17 Algorithmic & Analyticity Master Pipeline (`∀ d ≥ 3`)
-/

section CompleteAlgorithmicPipelineND

/-- **End-to-End Two-Stage Closed-Form Recovery Guarantee for a Contrast `η ∈ L^∞(X)` (`∀ d ≥ 3`):**
states that whenever `η` has `H^α` energy `≤ S_H²` and `0 < δ ≤ δ_warm(R_b)`, from ANY noisy
discrete real-sphere array `A_noisy` (ZERO integrability hypotheses!):
1. Stage 1 uses ONLY `M₁(δ) · M₂(δ) ≤ C_samp · log(1 / δ)` discrete sensor angles on `S^{d-1}`,
2. Stage 1 lands automatically inside the Stage-2 quadratic basin `‖η₀ - η_star‖ ≤ ρ₀ ≤ R_b / 2`,
3. Stage 2 clean iterations accelerate doubly-exponentially `≤ ρ₀ · (1 / 2)^{2^n - 1} → 0`,
4. Stage 2 noisy iterations reach the **optimal linear floor `≤ 5 κ δ_gn`** in
   `⌈log₂(ρ₀ / (κ δ_gn))⌉ = O(log(1 / δ_gn))` closed-form Banach Gauss–Newton steps! -/
def TwoStageDFTGaussNewtonBasin {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R L : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) (k₀ M_η α S_H R_b : ℝ) (η : LInfRd d X) : Prop :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
  (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
  ∀ {δ : ℝ}, 0 < δ → δ ≤ twoStageWarmStartThresholdND d X R k₀ L M_η α S_H R_b →
  ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
    AEStronglyMeasurable
      (dftRealSphereFourierEstND hd k₀ (realSphereReconScaleND R k₀ δ)
        (realSphereReconOrder1ND R k₀ δ) (realSphereReconOrder2ND R k₀ δ) A_noisy) volume →
    (∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
      ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k₀ α δ),
      ∀ j ∈ Finset.range (dftGrid1ND R k₀ δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k₀ δ),
        ‖A_noisy ζ (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ) -
          scatteringAmpRealND k₀ η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ))‖ ≤ δ) →
    let s := realSphereReconScaleND R k₀ δ
    let N₁ := realSphereReconOrder1ND R k₀ δ
    let N₂ := realSphereReconOrder2ND R k₀ δ
    let ρ := realSphereReconCutoffND d R k₀ α δ
    let ρ₀ := dftReconLogConstND d X R k₀ L M_η α S_H *
      (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    ((dftGrid1ND R k₀ δ * dftGrid2ND R k₀ δ : ℕ) : ℝ) ≤
      dftSampleComplexityConstND R k₀ * Real.log (1 / δ) ∧
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
        (dftRealSphereFourierEstND hd k₀ s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
      (‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
          (hnorm.trans_lt hα1) k₀ s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star) 0 -
          η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
      ((∀ n : ℕ,
          ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) k₀ s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star) n -
            η_star‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
          (hnorm.trans_lt hα1) k₀ s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star))
          atTop (𝓝 η_star)) ∧
      (∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
        0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
        (∀ n : ℕ,
          ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) k₀ s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
            (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
        (0 < δ_gn → ∀ n : ℕ,
          Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
          ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) k₀ s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
            5 * κ * δ_gn))

/-- Existence of a strictly positive Gauss–Newton basin `R_b > 0` and warm-start threshold
`δ_warm > 0` for `TwoStageDFTGaussNewtonBasin` in every `d ≥ 3`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem exists_twoStageDFTGaussNewtonBasin_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R L : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd d)}
    (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ M_η α S_H : ℝ} (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η) (hα : 0 < α)
    (hSH : 0 ≤ S_H) :
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageWarmStartThresholdND d X R k₀ L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        TwoStageDFTGaussNewtonBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
          k₀ M_η α S_H R_b η :=
  twoStage_dft_to_gaussNewton_endToEnd_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hnorm hα1
    hk₀ hRL hM_η hα hSH

/-- **COMPLETE TRACK A STEPS 11–17 ALGORITHMIC & ANALYTICITY PIPELINE (`∀ d ≥ 3`):**
simultaneously certifies across every dimension `d ≥ 3` and every nonempty FUP-regularized
multi-angle sensor array `[Fintype ι] [Nonempty ι]`:
- **(A)** Banach analyticity, `C^∞` smoothness, exact Fréchet/IFT Jacobian & sharp finite-FUP vs
  infinite-physical condition-number dichotomy + no-Lipschitz-inverse theorem (Step 11);
- **(B)** Purely real-sphere `S^{d-1}` full-aperture (Step 12) AND arbitrary limited-aperture patch
  `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` (Step 14) global logarithmic stability for arbitrarily strong
  `H^α` contrasts;
- **(C)** Explicit closed-form continuous 2D Fourier real-sphere reconstruction operator (Step 15);
- **(D)** End-to-end closed-form two-stage algorithm (`TwoStageDFTGaussNewtonBasin`, Steps 13, 16,
  17) + zero-noise convergence;
- **(E)** Sharp Mandache minimax optimality lower bound ruling out any Hölder reconstruction
  (Step 8). -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem closedForm_diffraction_tomography_complete_algorithmic_pipeline_ND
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
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    -- (A) Banach analyticity, exact Fréchet/IFT Jacobian & condition-number dichotomy (Step 11)
    ((∀ η : SupportedL2 X hX,
        maxWavenumber k_v ^ 2 * rieszKernelConst d α_r R * ‖η‖ < 1 →
        AnalyticAt ℂ S.totalField η ∧ AnalyticAt ℂ S.forwardMap η ∧
        ContDiffAt ℂ ⊤ S.forwardMap η ∧ HasFDerivAt S.forwardMap (forwardMapDeriv S η) η) ∧
      HasFDerivAt S.forwardMap S.firstBorn 0 ∧
      HasFDerivAt (S.invBornSum K) K 0 ∧
      (fderiv ℂ (S.invBornSum K) 0).comp (fderiv ℂ S.forwardMap 0) =
        ContinuousLinearMap.id ℂ (SupportedL2 X hX) ∧
      (∀ η : SupportedL2 X hX, ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1 →
        ∃ J_inv : (ι → L2R d) →L[ℂ] SupportedL2 X hX,
          J_inv.comp (forwardMapDeriv S η) = ContinuousLinearMap.id ℂ (SupportedL2 X hX) ∧
          ‖J_inv‖ ≤ ‖K‖ / (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)) ∧
      (‖fderiv ℂ S.forwardMap 0‖ ≤ 1 ∧ ‖fderiv ℂ (S.invBornSum K) 0‖ ≤ κ ∧
        ∀ η : SupportedL2 X hX, ‖η‖ ≤ κ * ‖(fderiv ℂ S.forwardMap 0) η‖) ∧
      ((∀ ε : ℝ, 0 < ε →
          ∃ η : LInfRd d (Metric.closedBall (0 : Rd d) R),
            let η_L2 : L2R d := contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η
            0 < ‖η_L2‖ ∧
            ∀ ω θ' : Rd d, ‖ω‖ = 1 → ‖θ'‖ = 1 →
              ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ'‖ <
                ε * ‖η_L2‖) ∧
        (∀ L_lip : ℝ, 0 ≤ L_lip →
          ¬ (∀ (η : LInfRd d (Metric.closedBall (0 : Rd d) R)) (δ : ℝ),
              (∀ ω θ' : Rd d, ‖ω‖ = 1 → ‖θ'‖ = 1 →
                ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ'‖ ≤ δ) →
              ‖contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η‖ ≤ L_lip * δ)))) ∧
    -- (B) Full-sphere (Step 12) & limited-aperture patch (Step 14) real-S^{d-1} log stability
    ((∀ (η₁ η₂ : LInfRd d X), ‖η₁‖ ≤ M_η → ‖η₂‖ ≤ M_η →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ realSphereLogThresholdND R k₀ L M_η →
          (let c_pw := 164 * R / |k₀|
           let s := Real.sqrt (Real.log (1 / δ) / (8 * c_pw))
           let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
           ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ∀ φ θ : ℝ,
             ‖scatteringAmpRealND k₀ η₁
                 (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η₁ hs hRL)
                 (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
               scatteringAmpRealND k₀ η₂
                 (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η₂ hs hRL)
                 (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) →
          ‖contrastExtL2ND hX hR hXsub η₁ - contrastExtL2ND hX hR hXsub η₂‖ ≤
            realSphereLogStabilityConstND d X R k₀ L M_η α S_H *
              (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
      (∀ (η₁ η₂ : LInfRd d X), ‖η₁‖ ≤ M_η → ‖η₂‖ ≤ M_η →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ_p : ℝ}, 0 < δ_p → δ_p ≤ limitedApertureLogThresholdND R k₀ L M_η φ₁ φ₂ θ₁ θ₂ →
          (let c_pw := 164 * R / |k₀|
           let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
           let s_p := Real.sqrt (Real.log (1 / δ_p) / ((2 : ℝ) ^ (N + 1) * c_pw))
           let ρ_p := (s_p / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
           ∀ (hs : 0 < s_p), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ_p,
             ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
               ‖scatteringAmpRealND k₀ η₁
                   (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η₁ hs hRL)
                   (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
                 scatteringAmpRealND k₀ η₂
                   (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η₂ hs hRL)
                   (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ_p) →
          ‖contrastExtL2ND hX hR hXsub η₁ - contrastExtL2ND hX hR hXsub η₂‖ ≤
            limitedApertureLogStabilityConstND d X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
              (Real.log (1 / δ_p)) ^ (-(α / (2 * α + (d : ℝ)))))) ∧
    -- (C) Continuous closed-form real-sphere Fourier reconstructor (Step 15)
    ((∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ realSphereReconLogThresholdND R k₀ L M_η →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          AEStronglyMeasurable
            (realSphereFourierEstND hd k₀ (realSphereReconScaleND R k₀ δ)
              (realSphereReconOrder1ND R k₀ δ) (realSphereReconOrder2ND R k₀ δ) A_noisy) volume →
          (∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k₀ α δ),
            ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              IntervalIntegrable (fun θ : ℝ => A_noisy ζ φ θ) volume 0 (2 * Real.pi)) →
          (∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k₀ α δ),
            ∀ n ∈ Finset.Icc (-(realSphereReconOrder2ND R k₀ δ : ℤ))
                (realSphereReconOrder2ND R k₀ δ : ℤ),
              IntervalIntegrable (fun φ : ℝ => realFourierCoeff1D (fun θ => A_noisy ζ φ θ) n)
                volume 0 (2 * Real.pi)) →
          (∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
            ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k₀ α δ),
            ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              ‖A_noisy ζ φ θ -
                scatteringAmpRealND k₀ η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k₀ η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) →
          let s := realSphereReconScaleND R k₀ δ
          let N₁ := realSphereReconOrder1ND R k₀ δ
          let N₂ := realSphereReconOrder2ND R k₀ δ
          let ρ := realSphereReconCutoffND d R k₀ α δ
          ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
              (realSphereFourierEstND hd k₀ s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
            ‖realSphereClosedFormReconND hd k₀ s ρ N₁ N₂ A_noisy hmem -
                contrastExtL2ND hX hR hXsub η‖ ≤
              realSphereReconLogConstND d X R k₀ L M_η α S_H *
                (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
      Tendsto (fun δ' : ℝ => realSphereReconLogConstND d X R k₀ L M_η α S_H *
        (Real.log (1 / δ')) ^ (-(α / (2 * α + (d : ℝ))))) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    -- (D) End-to-End Two-Stage O(log(1/δ))-Sample 2D DFT -> Banach Gauss-Newton (Steps 13, 16, 17)
    ((∃ R_b : ℝ, 0 < R_b ∧
        0 < twoStageWarmStartThresholdND d X R k₀ L M_η α S_H R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          TwoStageDFTGaussNewtonBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
            k₀ M_η α S_H R_b η) ∧
      Tendsto (fun δ' : ℝ => dftReconLogConstND d X R k₀ L M_η α S_H *
        (Real.log (1 / δ')) ^ (-(α / (2 * α + (d : ℝ))))) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    -- (E) Sharp Mandache minimax optimality lower bound: no Hölder stability (Step 8)
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M : ℝ, max (2 * |k₀| / Real.pi + 1) 1 ≤ M →
        ∀ δ' : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k₀
              (contrastExtND (Metric.closedBall (0 : Rd d) R)
                (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ') →
          max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
              ‖ℛ (bornFarFieldND k₀ 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ' ^ γ)) := by
  have h11 := forwardMap_analyticity_frechet_condition_dichotomy_capstone_ND hd k_v θ_v
    hαr0 hαrd hR hX Y hY hXsub hnorm hα1 k₀
  have h12 := quantitative_real_sphere_continuation_capstone_ND hd hX hR hXsub hk₀ hRL M_η hM_η
    hα hSH
  have h17 := exists_twoStageDFTGaussNewtonBasin_ND hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
    hnorm hα1 hk₀ hM_η hα hSH
  refine ⟨h11, ⟨h12.1, ?_⟩, ⟨?_, ?_⟩, ⟨h17, ?_⟩, h12.2.2⟩
  · intro η₁ η₂ hη₁ hη₂ hsob₁_int hsob₁_le hsob₂_int hsob₂_le δ_p hδp_pos hδp_le hpatch
    exact limited_aperture_patch_to_L2_log_rate_ND hd hX hR hXsub hk₀ hRL η₁ η₂ hM_η hη₁ hη₂
      hα hSH hsob₁_int hsob₁_le hsob₂_int hsob₂_le hφ hθ hδp_pos hδp_le hpatch
  · intro η hη hsob_int hsob_le δ hδ_pos hδ_le A_noisy hF_meas hA_θ hA_φ hnoise
    exact realSphereClosedFormReconND_log_rate hd hX hR hXsub hk₀ hRL η hM_η hη hα hSH
      hsob_int hsob_le hδ_pos hδ_le A_noisy hF_meas hA_θ hA_φ hnoise
  · exact realSphereClosedFormReconND_tendsto_zero d X R k₀ L M_η α S_H hα
  · exact dftRealSphereClosedFormReconND_tendsto_zero d X R k₀ L M_η α S_H hα

end CompleteAlgorithmicPipelineND

/-!
## Section 2: Live High-Dim CRNT × Cohen FUP × Two-Stage 2D DFT → Gauss–Newton Tracking (`∀ d ≥ 3`)
-/

section LiveCRNTTwoStageTrackingND

theorem sqrt_succ_pos (m : ℕ) : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))

/-- **Dynamic Live Two-Stage 2D DFT → Banach Gauss–Newton Tracking Predicate (`∀ d = m + 1 ≥ 3`):**
certifies that an evolving biochemical contrast `Φ(x(t))` enjoys:
1. **All-Time Global Arbitrary-Contrast CGO Observability:** exact `S^{d-1} ↔ S^{d-1}_ℂ` CGO
   Fourier recovery and Sylvester–Uhlmann global uniqueness at EVERY time `t : ℝ` (even far outside
   any Born or Gauss–Newton basin!);
2. **Asymptotic Automatic Capture into `TwoStageDFTGaussNewtonBasin` (`∀ᶠ t in atTop`):**
   for all sufficiently large `t`, `‖Φ(x(t))‖ ≤ M_η`, `‖lInfToSupportedL2ND (Φ(x(t)))‖ ≤ R_b / 2`,
   AND `TwoStageDFTGaussNewtonBasin ... R_b (Φ(x(t)))` holds (`O(log(1/δ))` discrete real-sphere
   2D DFT samples → automatic Gauss–Newton basin capture → optimal linear `5 κ δ_gn` floor in
   `O(log(1/δ_gn))` closed-form iterations)! -/
def DynamicTwoStageDFTGaussNewtonTracking {m : ℕ} {S ι : Type*} [Fintype ι]
    (hd : 3 ≤ m + 1) (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1)) {α_r R L : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) (k₀ M_η α S_H R_b : ℝ)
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
    TwoStageDFTGaussNewtonBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
      k₀ M_η α S_H R_b (Φ (x t)))

/-- **Trajectory-Level Two-Stage 2D DFT → Banach Gauss–Newton Tracking Bridge:**
every convergent trajectory `x(t) → ceq` with `ContinuousAt Φ ceq`, `‖Φ ceq‖ < M_η`, and
`‖lInfToSupportedL2ND (Φ ceq)‖ < R_b / 2` satisfies `DynamicTwoStageDFTGaussNewtonTracking`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem dynamicTwoStageDFTGaussNewtonTracking_of_tendsto {m : ℕ} {S ι : Type*}
    [Fintype ι] (hd : 3 ≤ m + 1) (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1))
    {α_r R L : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ M_η α S_H R_b : ℝ} (hk₀ : k₀ ≠ 0)
    (h2stage : ∀ (η : LInfRd (m + 1) X), ‖η‖ ≤ M_η →
      ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
      TwoStageDFTGaussNewtonBasin hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub hnorm hα1
        k₀ M_η α S_H R_b η)
    {Φ : (S → ℝ) → LInfRd (m + 1) X} {x : ℝ → S → ℝ} {ceq : S → ℝ}
    (hΦ : ContinuousAt Φ ceq) (hx : Tendsto x atTop (𝓝 ceq))
    (hΦM : ‖Φ ceq‖ < M_η) (hΦRb : ‖lInfToSupportedL2ND hX hR hXsub (Φ ceq)‖ < R_b / 2) :
    DynamicTwoStageDFTGaussNewtonTracking hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
      hnorm hα1 k₀ M_η α S_H R_b Φ x := by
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

/-- **Fixed-Geometry Pillar #2 (High-Dim CRNT GAC) × Step 17 (End-to-End Two-Stage 2D DFT →
Banach Gauss–Newton) Bridge (`∀ d = m + 1 ≥ 3`):**
for ANY FUP-regularized scatterer/sensor geometry `(X, Y)` with nonempty finite array
`[Fintype ι] [Nonempty ι]`, there exists a strictly positive Gauss–Newton basin `R_b > 0` with
warm-start threshold `δ_warm > 0` such that EVERY complex-balanced high-dimensional reaction
network `N` obeying Pillar #2's projected face criterion admits a unique positive equilibrium
`ceq`, and whenever a continuous refractive-index coupling `Φ` puts `Φ(ceq)` strictly inside
`‖Φ(ceq)‖ < M_η` and `‖lInfToSupportedL2ND (Φ(ceq))‖ < R_b / 2`, EVERY live trajectory `x(t)`
converges to `ceq` AND enjoys `DynamicTwoStageDFTGaussNewtonTracking`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem crnt_gac_to_twoStage_dft_gaussNewton_of_fup_ND {m : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j)) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1))
    {α_r L k₀ M_η α S_H : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hRL : 2 * R < L) (hk₀ : k₀ ≠ 0) (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageWarmStartThresholdND (m + 1) X R k₀ L M_η α S_H R_b ∧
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
              DynamicTwoStageDFTGaussNewtonTracking hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
                hnorm hα1 k₀ M_η α S_H R_b Φ x) := by
  obtain ⟨R_b, hRb_pos, hδ_warm_pos, h2stage⟩ :=
    exists_twoStageDFTGaussNewtonBasin_ND hd k_v θ_v hαr0 hαrd hR hRL hX Y hY hXsub
      hnorm hα1 hk₀ hM_η hα hSH
  refine ⟨R_b, hRb_pos, hδ_warm_pos, ?_⟩
  intro S ρ_net _ _ N k_rate hk cstar hcstar hcb hface x₀ hx₀ Φ
  obtain ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, hconv⟩, huniq⟩ :=
    globalAttractor_of_highDim_faceCriterion N hk hcstar hcb hface hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, fun hΦ hΦM hΦRb x hx0 hderiv => ?_⟩,
    fun y ⟨hy, hyClass, hyEq, hyCB, _⟩ => huniq y ⟨hy, hyClass, hyEq, hyCB, fun z hz0 hz =>
      tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hz
        (hz0 ▸ hx₀) hy (hz0 ▸ hyClass) hyEq⟩⟩
  have htx : Tendsto x atTop (𝓝 ceq) := hconv x hx0 hderiv
  exact ⟨htx, dynamicTwoStageDFTGaussNewtonTracking_of_tendsto hd k_v θ_v hαr0 hαrd hR hRL
    hX Y hY hXsub hnorm hα1 hk₀ h2stage hΦ htx hΦM hΦRb⟩

/-- **Pillar #2 (High-Dim CRNT GAC) × Pillar #6B (Cohen FUP in `ℝ^{m+1}`) × Step 17 (End-to-End
Two-Stage 2D DFT → Banach Gauss–Newton):**
couples Cohen's all-dimension Fractal Uncertainty Principle directly into
`crnt_gac_to_twoStage_dft_gaussNewton_of_fup_ND` on every porous geometry `(X, Y)`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem crnt_highDim_gac_to_twoStage_dft_gaussNewton_ND {m : ℕ} (hd : 3 ≤ m + 1)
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
        ∀ (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1)) {α_r L k₀ M_η α S_H : ℝ}
          (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
          (hRL : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) < L)
          (_ : k₀ ≠ 0) (_ : 0 ≤ M_η) (_ : 0 < α) (_ : 0 ≤ S_H),
          ∃ R_b : ℝ, 0 < R_b ∧
            0 < twoStageWarmStartThresholdND (m + 1) X (Real.sqrt ((m + 1 : ℕ) : ℝ))
              k₀ L M_η α S_H R_b ∧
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
                    DynamicTwoStageDFTGaussNewtonTracking hd k_v θ_v hαr0 hαrd
                      (sqrt_succ_pos m) hRL hX Y hY
                      (cube_subset_closedBall_sqrtD hXcube) hnorm hCh k₀ M_η α S_H R_b Φ x) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := m + 1) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X hX hh hXcube hXpor ι _ _ Y hY hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh⟩ := hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh
    hXcube hXpor hYcube hYpor
  exact ⟨hnorm, hCh, fun k_v θ_v α_r L k₀ M_η α S_H hαr0 hαrd hRL hk₀ hM_η hα hSH =>
    crnt_gac_to_twoStage_dft_gaussNewton_of_fup_ND hd hX (sqrt_succ_pos m)
      (cube_subset_closedBall_sqrtD hXcube) Y hY hnorm hCh k_v θ_v hαr0 hαrd hRL
      hk₀ hM_η hα hSH⟩

end LiveCRNTTwoStageTrackingND

/-!
## Section 3: Crown-Jewel ATLAS Master Theorem for Closed-Form Nonlinear Diffraction Tomography
-/

section CrownJewelMasterTheorem

/-- **CROWN-JEWEL MASTER THEOREM — CLOSED-FORM SOLUTION TO THE NONLINEAR INVERSE SCATTERING
PROBLEM OF DIFFRACTION TOMOGRAPHY (`∀ d ≥ 3`, ALL SIX ATLAS PILLARS + BRIDGE 2 + LIVE CRNT +
TRACK A STEPS 1–17):**
Single machine-verified theorem under standard Lean axioms ONLY
(`[propext, Classical.choice, Quot.sound]`) simultaneously certifying:
1. **(All Six ATLAS Pillars + Bridge 2 + Evanescent DtN Minimax Optimality):**
   StatMech 3D Ising/Percolation, Kadison–Singer, 4D Sphere Packing two-sided bracket,
   Beurling–Ahlfors `1.547`, Full Ten Martini Cantor spectrum, non-vacuous 3D super-Ewald
   Helmholtz witnesses, Bridge 2 (critical Ten Martini resolvent, Fock heat–Beurling commutation,
   2D planar Anderson checkerboard 2-paving), and exact `Ω((log(C₂ / δ))^{-α_s})` evanescent
   boundary-DtN minimax lower bound.
2. **(Complete Track A Steps 11–17 Algorithmic & Analyticity Pipeline — `∀ d ≥ 3`):**
   - Banach analyticity, exact Fréchet/IFT Jacobian & sharp finite-FUP vs infinite-physical
     condition-number dichotomy + impossibility of any Lipschitz inverse;
   - Purely real-sphere `S^{d-1}` arbitrary limited-aperture patch logarithmic stability;
   - End-to-end two-stage closed-form algorithm (`TwoStageDFTGaussNewtonBasin`: `O(log(1/δ))` 2D
     DFT warm-start → automatic basin capture below `δ_warm > 0` → doubly-exponential clean
     acceleration → optimal linear `5 κ δ_gn` floor in `⌈log₂(ρ₀ / (κ δ_gn))⌉` Gauss–Newton steps);
   - Sharp Mandache minimax optimality lower bound ruling out any Hölder reconstruction.
3. **(Live High-Dim CRNT × Cohen FUP × End-to-End Two-Stage 2D DFT → Banach Gauss–Newton
   Biochemical Trajectory Tracking):** `crnt_highDim_gac_to_twoStage_dft_gaussNewton_ND`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem atlas_closedForm_nonlinear_diffraction_tomography_master_theorem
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
    -- (I) All Six ATLAS Pillars + Bridge 2 + Evanescent DtN Minimax Optimality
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
      ((IsOpen (realResolventSet α_amo coupling θ_amo) ∧
          Dense (realResolventSet α_amo coupling θ_amo)) ∧
        (∀ {t : ℝ} (ht : 0 ≤ t),
          heatFlowR2 t ht * beurlingR2CLM = beurlingR2CLM * heatFlowR2 t ht) ∧
        (∃ r : ℕ, 0 < r ∧
          ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
            ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h_dis) h_dis)),
            ∃ H : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ),
              IsSelfAdjoint H ∧ IsPlanarAndersonOp v H ∧ ‖H‖ ≤ 4 + h_dis ∧
              (∀ j : Fin 2,
                diagProj (checkerboardColor ⁻¹' {j}) *
                  (andersonOpEquiv H - diagExpect (andersonOpEquiv H)) *
                  diagProj (checkerboardColor ⁻¹' {j}) = 0))) ∧
      (let g : ℝ := Ld / 2 - Rd_rad;
        let C₂ : ℝ := k₀ ^ 2 * (unitBallVol (m + 1) * Rd_rad ^ (m + 1));
        let c₁ : ℝ := 2 ^ (-(α_s / 2)) *
          Real.sqrt (unitBallVol (m + 1) * (Rd_rad / 2) ^ (m + 1));
        let M₀ : ℝ := max (2 * |k₀|) 1;
        ∀ {δ : ℝ}, 0 < δ → δ ≤ C₂ * Real.exp (-g * M₀) →
          let M_δ : ℝ := (1 / g) * Real.log (C₂ / δ);
          ‖evanescentBoundaryProbeND (by omega : 2 ≤ m + 1) b k₀ M_δ Ld
            (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M_δ)‖ ≤ δ ∧
          ∀ ℛ : ℂ → L2R (m + 1),
            (c₁ * g ^ α_s / 2) * (Real.log (C₂ / δ)) ^ (-α_s) ≤
              max ‖ℛ 0 - 0‖
                ‖ℛ 0 - modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M_δ‖)) ∧
    -- (II) Complete Track A Steps 11–17 Algorithmic & Analyticity Pipeline (∀ d = m + 1 ≥ 3)
    (let Sd := multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) kd θd hαr0 hαrd hRd hXd Yd hYd hXdsub
      let Kd := multiAnglePapoulisGerchbergCLMND hXd Yd hYd (hnormd.trans_lt hαd1)
      let κ := Real.sqrt (Fintype.card ιd : ℝ) * (1 - α_fd)⁻¹
      -- (II.1) Analyticity, exact Fréchet/IFT Jacobian & condition-number dichotomy
      (HasFDerivAt Sd.forwardMap Sd.firstBorn 0 ∧
        HasFDerivAt (Sd.invBornSum Kd) Kd 0 ∧
        (fderiv ℂ (Sd.invBornSum Kd) 0).comp (fderiv ℂ Sd.forwardMap 0) =
          ContinuousLinearMap.id ℂ (SupportedL2 Xd hXd) ∧
        ‖fderiv ℂ Sd.forwardMap 0‖ ≤ 1 ∧ ‖fderiv ℂ (Sd.invBornSum Kd) 0‖ ≤ κ ∧
        (∀ L_lip : ℝ, 0 ≤ L_lip →
          ¬ (∀ (η : LInfRd (m + 1) (Metric.closedBall (0 : Rd (m + 1)) Rd_rad)) (δ : ℝ),
              (∀ ω θ' : Rd (m + 1), ‖ω‖ = 1 → ‖θ'‖ = 1 →
                ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd (m + 1)) Rd_rad) η)
                  ω θ'‖ ≤ δ) →
              ‖contrastExtL2ND isClosed_closedBall.measurableSet hRd Subset.rfl η‖ ≤ L_lip * δ))) ∧
      -- (II.2) Arbitrary limited-aperture real-patch S^{d-1} -> L²(ℝᵈ) logarithmic stability
      (∀ (η₁ η₂ : LInfRd (m + 1) Xd), ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
        Integrable (fun ζ : Rd (m + 1) => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND Xd η₁) ζ‖ ^ 2)
          volume →
        (∫ ζ : Rd (m + 1), ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND Xd η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
        Integrable (fun ζ : Rd (m + 1) => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND Xd η₂) ζ‖ ^ 2)
          volume →
        (∫ ζ : Rd (m + 1), ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND Xd η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ_p : ℝ}, 0 < δ_p → δ_p ≤ limitedApertureLogThresholdND Rd_rad k₀ Ld M φ₁ φ₂ θ₁ θ₂ →
          (let c_pw := 164 * Rd_rad / |k₀|
           let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
           let s_p := Real.sqrt (Real.log (1 / δ_p) / ((2 : ℝ) ^ (N + 1) * c_pw))
           let ρ_p := (s_p / Real.pi) ^ (2 / (2 * α_s + ((m + 1 : ℕ) : ℝ)))
           ∀ (hs : 0 < s_p), ∀ ζ ∈ Metric.closedBall (0 : Rd (m + 1)) ρ_p,
             ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
               ‖scatteringAmpRealND k₀ η₁
                   (cgoWavefieldL2ND hd hXd hRd hXdsub ((2 * Real.pi) • ζ) k₀ η₁ hs hRLd)
                   (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
                 scatteringAmpRealND k₀ η₂
                   (cgoWavefieldL2ND hd hXd hRd hXdsub ((2 * Real.pi) • ζ) k₀ η₂ hs hRLd)
                   (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ_p) →
          ‖contrastExtL2ND hXd hRd hXdsub η₁ - contrastExtL2ND hXd hRd hXdsub η₂‖ ≤
            limitedApertureLogStabilityConstND (m + 1) Xd Rd_rad k₀ Ld M α_s S_H φ₁ φ₂ θ₁ θ₂ *
              (Real.log (1 / δ_p)) ^ (-(α_s / (2 * α_s + ((m + 1 : ℕ) : ℝ))))) ∧
      -- (II.3) End-to-End Two-Stage O(log(1/δ))-Sample 2D DFT -> O(log(1/δ_gn)) Gauss-Newton
      (∃ R_b : ℝ, 0 < R_b ∧
        0 < twoStageWarmStartThresholdND (m + 1) Xd Rd_rad k₀ Ld M α_s S_H R_b ∧
        ∀ (η : LInfRd (m + 1) Xd), ‖η‖ ≤ M →
          ‖lInfToSupportedL2ND hXd hRd hXdsub η‖ ≤ R_b / 2 →
          TwoStageDFTGaussNewtonBasin hd kd θd hαr0 hαrd hRd hRLd hXd Yd hYd hXdsub
            hnormd hαd1 k₀ M α_s S_H R_b η) ∧
      -- (II.4) Sharp Mandache minimax no-Hölder optimality lower bound
      (∀ (ℛ : (Rd (m + 1) → Rd (m + 1) → ℂ) → L2R (m + 1)) {C γ : ℝ}, 0 ≤ C → 0 < γ →
        ¬ (∀ M' : ℝ, max (2 * |k₀| / Real.pi + 1) 1 ≤ M' →
          ∀ δ' : ℝ, (∀ ω θ : Rd (m + 1), ‖ω‖ = 1 → ‖θ‖ = 1 →
              ‖bornFarFieldND k₀
                (contrastExtND (Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
                  (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M')) ω θ‖ ≤ δ') →
            max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
                ‖ℛ (bornFarFieldND k₀ 0) -
                  modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M'‖ ≤ C * δ' ^ γ))) ∧
    -- (III) Live High-Dim CRNT × Cohen FUP × Two-Stage 2D DFT -> Gauss-Newton Tracking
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
        ∀ (k_v : ι → ℝ) (θ_v : ι → Rd (m + 1)) {α_r' L' k₀' M_η' α' S_H' : ℝ}
          (hαr0' : 0 < α_r') (hαrd' : 2 * α_r' < ((m + 1 : ℕ) : ℝ))
          (hRL' : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) < L')
          (_ : k₀' ≠ 0) (_ : 0 ≤ M_η') (_ : 0 < α') (_ : 0 ≤ S_H'),
          ∃ R_b : ℝ, 0 < R_b ∧
            0 < twoStageWarmStartThresholdND (m + 1) X (Real.sqrt ((m + 1 : ℕ) : ℝ))
              k₀' L' M_η' α' S_H' R_b ∧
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
                    DynamicTwoStageDFTGaussNewtonTracking hd k_v θ_v hαr0' hαrd'
                      (sqrt_succ_pos m) hRL' hX Y hY
                      (cube_subset_closedBall_sqrtD hXcube) hnorm hCh k₀' M_η' α' S_H' R_b
                      Φ x)) := by
  have h6 := all_six_pillars_diffraction_tomography_convergence
  have hb2 := bridge2_spectral_quasiconformal_fock_capstone hα_amo hc_amo θ_amo hε hh_dis ν hν M
    hM hp
  have hev := evanescent_boundary_probe_mandache_lower_bound_ND (by omega : 2 ≤ m + 1) b hk₀ hRd
    hRLd hαs
  have hpipe := closedForm_diffraction_tomography_complete_algorithmic_pipeline_ND
    hd kd θd hαr0 hαrd hRd hXd Yd hYd hXdsub hnormd hαd1 hk₀ hRLd hM hαs hSH hφ hθ
  have hcrnt2 := crnt_highDim_gac_to_twoStage_dft_gaussNewton_ND hd ν hν
  refine ⟨⟨⟨⟨h6.1.1, h6.1.2.1, h6.1.2.2.1⟩, h6.2.2.1.2.1, ⟨h6.2.2.2.1.1, h6.2.2.2.1.2.1⟩,
        fun p' hp' _ => (h6.2.2.2.2.1 p' hp').1, h6.2.2.2.2.2.1, h6.2.2.2.2.2.2⟩,
      ⟨⟨hb2.1.1, hb2.1.2.1⟩, hb2.2.2.2.1.2.1, ?_⟩, ?_⟩,
    ⟨⟨hpipe.1.2.1, hpipe.1.2.2.1, hpipe.1.2.2.2.1,
        hpipe.1.2.2.2.2.2.1.1, hpipe.1.2.2.2.2.2.1.2.1, hpipe.1.2.2.2.2.2.2.2⟩,
      hpipe.2.1.2, hpipe.2.2.2.1.1, hpipe.2.2.2.2⟩,
    hcrnt2⟩
  · obtain ⟨rA, hrA, hA⟩ := hb2.2.2.2.2
    refine ⟨rA, hrA, ?_⟩
    filter_upwards [hA] with v hv
    obtain ⟨H, hHsa, hHeq, hHnorm, hChk, -, -⟩ := hv
    exact ⟨H, hHsa, hHeq, hHnorm, hChk⟩
  · obtain ⟨_, _, _, hbd⟩ := hev
    dsimp only
    intro δ hδ0 hδle
    exact ⟨(hbd hδ0 hδle).2.1, (hbd hδ0 hδle).2.2⟩

end CrownJewelMasterTheorem

end Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem
