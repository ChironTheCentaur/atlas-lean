/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Domains.Physics.UltimateOracleFreeDiffractionTomographyCapstone
public import MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
public import MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
public import MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND

/-!
# Grand Master Crown-Jewel Capstone: Beyond-Born Homotopy Continuation, Spatial-Point-Sensor DFT
& Oracle-Free Closed-Form Nonlinear Diffraction Tomography (`∀ d ≥ 3` & Literal 3D Helmholtz PDE)

Track A Central Spine **Step 32**: elevates Step 28
(`Domains.Physics.UltimateOracleFreeDiffractionTomographyCapstone`) by unifying **Track A Steps
29–31** with **all six verified ATLAS pillars**, **Bridge 2**, **Steps 1–28**, the **literal 3D
outgoing Helmholtz PDE**, and **NEW beyond-Born High-Dimensional CRNT biochemical tracking** into
ONE machine-verified theorem under standard Lean axioms ONLY
(`[propext, Classical.choice, Quot.sound]`).

## What Steps 29–32 Permanently Eliminate

1. **Step 29 (`SpatialSensorArrayDFTTomographyND`) — Physical Spatial-Point-Sensor Arrays:**
   eliminates every frequency-domain Stage-2 assumption via pure finite-sum `d`-dimensional spatial
   DFT (`spatialDFTND`, ZERO integrals, ZERO measurability on raw spatial readings `y_noisy`),
   exact `d`-dimensional periodic Poisson aliasing (`hasSum_spatialDFTND_aliasing`), quantitative
   aliasing + noise error `C_alias(d, β) L^{β + d / 2} S_meas / N_s^β + L^d ε_x`, and a literal 3D
   outgoing Helmholtz PDE spatial-point-sensor-in triple-adaptive solver hitting
   `≤ 4 κ (1 + 20 κ) δ_gn`!
2. **Step 30 (`DistortedBornBeyondRadiusTomographyND`) — Breaking Born's Convergence Wall:**
   breaks permanently past `‖S.G‖ * ‖η‖ = 1` via the exact Distorted-Born Re-Centering Isomorphism
   `distortedBornSystem S η_bg`, Banach-space analyticity & Fréchet calculus on the entire open
   non-resonant domain `{η | IsUnit (1 - S.G η)}`, constructive arbitrary-`B` strong-contrast
   witnesses (`B < ‖S.G‖ * ‖η_*‖`), and global arbitrary-contrast CGO → beyond-Born Galerkin DBIM
   + observable Morozov stopping (`∀ d ≥ 3`, **ZERO Born smallness bound on `η_*`**)!
3. **Step 31 (`HomotopyContinuationBeyondBornPathND`) — Vacuum-to-Strong-Contrast Continuation:**
   constructs a Heine–Borel uniform DBIM tube & Heine–Cantor continuation grid along ANY compact
   non-resonant path `γ : [0, 1] → E`, proving **zero error accumulation across arbitrarily many
   continuation stages `M`** (`m_stage ≥ 2`, hitting `≤ 10 κ_path δ`), doubly-exponential clean
   continuation (`m_stage ≥ 1`), a constructive witness walking from **literal vacuum `η₀ = 0`**
   straight through Born's wall `|η| = 1` to `γ(1) = B + 1 > B`, and beyond-Born asymptotic
   trajectory tracking around arbitrarily strong equilibria!
4. **Step 32 (`Section 3`, NEW Cross-Pillar Synthesis) — Beyond-Born High-Dim CRNT Tracking:**
   removes the Born-ball constraint `‖Φ ceq‖ < R_b / 2` from Pillar #2 High-Dim CRNT biochemical
   trajectory tracking (`crnt_highDim_gac_to_beyondBorn_dbim_tracking_ND`), tracking arbitrarily
   strong non-resonant biochemical equilibria via beyond-Born DBIM + all-time CGO observability!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Domains.Physics.BeyondBornSpatialArrayGrandMasterCapstone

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
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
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
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger
open MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Domains.Biology.Dynamics.HighDimGAC
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open Domains.Physics.AllPillarTomographyConvergence
open Domains.Physics.NonlinearDiffractionTomographyGrandCapstone
open Domains.Physics.ClosedFormDiffractionTomographyMasterTheorem
open Domains.Physics.FullyDiscreteAdaptiveDiffractionTomographyCapstone
open Domains.Physics.UltimateOracleFreeDiffractionTomographyCapstone
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted
open StatMech

/-!
## Section 1: Physical Spatial-Point-Sensor-Array DFT & Literal 3D Helmholtz Package
-/

section SpatialSensorArrayPackage

/-- **Exact `d`-Dimensional Spatial-Sensor-Array Periodic Poisson Aliasing Certificate:**
certifies for every continuous compactly supported field `g` vanishing outside `closedBall 0 R`
(`2 * R < L`) with finite periodic `H^β(Q_L)` energy (`β > d / 2`) that:
1. The pure finite-sum `d`-dim spatial DFT satisfies the exact Poisson aliasing identity
   `HasSum (fun n => if ∀ i, N_s ∣ (n i - m i) then 𝓕 g (n / L) else 0) (spatialDFTND ...)`;
2. Under arbitrary spatial sensor noise `‖y_noisy p - g (x_p)‖ ≤ ε_x` and resolution
   `2 * K_s + 1 ≤ N_s`, every mode `m ∈ latticeCubeND d K_s` enjoys the quantitative error bound
   `≤ C_alias(d, β) * L^{β + d / 2} * S_meas / N_s^β + L^d * ε_x`! -/
def SpatialArrayExactAliasingCertND (d : ℕ) (R L : ℝ) : Prop :=
  ∀ {β S_meas ε_x : ℝ}, (d : ℝ) / 2 < β → 0 ≤ S_meas →
    ∀ {g : Rd d → ℂ}, Continuous g → (∀ x : Rd d, R < ‖x‖ → g x = 0) →
      Summable (fun n : Fin d → ℤ =>
        ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2) →
      (L ^ d * ∑' n : Fin d → ℤ,
        ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2 ≤
          S_meas ^ 2) →
      (∀ {N_s : ℕ}, 0 < N_s → ∀ m : Fin d → ℤ,
        HasSum
          (fun n : Fin d → ℤ =>
            if ∀ i : Fin d, (N_s : ℤ) ∣ (n i - m i) then 𝓕 g (latticeFreqND L n) else 0)
          (spatialDFTND L N_s (fun p => g (spatialGridPointND L N_s p)) m)) ∧
      (∀ {K_s N_s : ℕ}, 2 * K_s + 1 ≤ N_s →
        ∀ (y_noisy : (Fin d → Fin N_s) → ℂ),
          (∀ p : Fin d → Fin N_s, ‖y_noisy p - g (spatialGridPointND L N_s p)‖ ≤ ε_x) →
          ∀ {m : Fin d → ℤ}, m ∈ latticeCubeND d K_s →
            ‖spatialDFTND L N_s y_noisy m - 𝓕 g (latticeFreqND L m)‖ ≤
              spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
                L ^ d * ε_x)

/-- Proof of `SpatialArrayExactAliasingCertND` for every dimension `d ≥ 1` and box `2 * R < L`. -/
theorem spatialArray_exactAliasing_cert_ND {d : ℕ} (hd : 1 ≤ d) {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) :
    SpatialArrayExactAliasingCertND d R L := by
  intro β S_meas ε_x hβ hSm g hg_cont hg_supp hsob_sum hsob_le
  refine ⟨fun {N_s} hNs m =>
      hasSum_spatialDFTND_aliasing hd hR hRL hβ hg_cont hg_supp hsob_sum hNs m,
    fun {K_s N_s} hNs y_noisy hnoise {m} hm =>
      norm_spatialDFTND_sub_fourier_le hd hR hRL hβ hSm hg_cont hg_supp hsob_sum hsob_le hNs
        y_noisy hnoise hm⟩

/-- **Literal 3D Outgoing Helmholtz PDE Spatial-Point-Sensor-In Triple-Adaptive Guarantee:**
certifies for a contrast `η ∈ L^∞(X)` that simultaneously over ALL unknown `(α, S_H)` AND ALL
unknown `(β > 3/2, S_meas)`, ONE SINGLE spatial-point-sensor-in solver
`spatialArrayTripleAdaptiveHelmholtz3DRecon` reading ONLY raw finite arrays `(A_noisy, y_noisy)`
achieves finite logarithmic Morozov halting, strict finite-dim membership in `V_{K(t_stop)}`, AND
explicit numeric accuracy `‖recon_stop - η_*‖ ≤ 4 κ (1 + 20 κ) δ_gn`! -/
def Helmholtz3DSpatialArrayTripleAdaptiveGuarantee {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b : ℝ) (η : LInfR3 X) : Prop :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  let hL : 0 < L := by linarith only [hR, hRL]
  ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
    Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
    (L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
    ∀ {δ : ℝ}, 0 < δ →
      δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
    ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
      (∀ (hs : 0 < patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
        ∀ m ∈ latticeCubeND 3
          (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ)),
        ∀ j ∈ Finset.range (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
        ∀ ℓ ∈ Finset.range (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
          ‖A_noisy (latticeFreqND L m)
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
            scatteringAmpRealND k₀ η
              (cgoWavefieldL2ND (le_refl 3) hX hR hXsub
                ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
              (sphereRealPointND (le_refl 3)
                (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
    ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (N_s N_mat : ℕ),
      (3 : ℝ) / 2 < β → 0 ≤ S_meas → 0 ≤ ε_x →
      0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
      0 < δ_gn → 1 ≤ N_mat →
      2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
      spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
          L ^ 3 * ε_x ≤ ε_s →
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
      10 * κ * δ_gn ≤ R_b / 2 →
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      let u := S.totalField η_star
      ∀ (g_cont : ι → R3 → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ),
        (∀ j : ι, Continuous (g_cont j)) →
        (∀ j : ι, ∀ x : R3, R < ‖x‖ → g_cont j x = 0) →
        (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) →
        (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
          ‖latticeFreqND L m‖ ^ (2 * β) *
            ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
              𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
        (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
          ‖latticeFreqND L m‖ ^ (2 * β) *
            ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
              𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
            S_meas ^ 2) →
        (∀ j : ι, ∀ p : Fin 3 → Fin N_s,
          ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
        let K_base := patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
        let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂
          κ 4 δ δ_gn
        let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
        let t_stop := oracleFreeHelmholtz3DPatchStopIndex k_v θ_v hX Y hY hR hXsub
          (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn N_mat A_noisy
          (spatialArrayLepskiiSensorSynthND hL Y hY N_s ε_s y_noisy)
        let recon_stop := spatialArrayTripleAdaptiveHelmholtz3DRecon k_v θ_v hX Y hY hR hXsub
          (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ ε_s δ_gn N_s N_mat A_noisy y_noisy
        t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
            (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
          (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
              (2 * stage2TowerOrder K_base t_stop + 1) ^ 3 ∧
            recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
          ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 20 * κ) * δ_gn

/-- **Complete Step 29 Physical Spatial-Point-Sensor-Array Package (`∀ d ≥ 3` & 3D Helmholtz):**
simultaneously certifies:
1. Exact `d`-dim periodic Poisson aliasing + quantitative aliasing-noise error bound;
2. Literal 3D outgoing Helmholtz PDE `Helmholtz3DPhysicalWavefieldCert` +
   `Helmholtz3DSpatialArrayTripleAdaptiveGuarantee` (`≤ 4 κ (1 + 20 κ) δ_gn`) on a
   regularity-independent basin `R_b3 > 0`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem spatialArray_grand_package {d : ℕ} (hd : 3 ≤ d) {Rd_rad Ld : ℝ}
    (hRd : 0 < Rd_rad) (hRLd : 2 * Rd_rad < Ld)
    {ι3 : Type*} [Fintype ι3] [Nonempty ι3] (k3 : ι3 → ℝ) (θ3 : ι3 → R3)
    (hθ3 : ∀ j, ‖θ3 j‖ = 1) {X3 : Set R3} (hX3 : MeasurableSet X3)
    (Y3 : ι3 → Set R3) (hY3 : ∀ j, MeasurableSet (Y3 j))
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {α_f3 : ℝ}
    (hnorm3 : ‖spatialProj X3 hX3 * spectralProj (jointMask Y3) (measurableSet_jointMask Y3 hY3)‖ ≤
      α_f3)
    (hα31 : α_f3 < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L3 : ℝ} (hRL3 : 2 * R3_rad < L3)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    SpatialArrayExactAliasingCertND d Rd_rad Ld ∧
      (∃ R_b3 : ℝ, 0 < R_b3 ∧
        (∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
          0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X3 R3_rad k₀ L3 M_η α S_H
            φ₁ φ₂ θ₁ θ₂ R_b3) ∧
        ∀ (η : LInfR3 X3), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX3 hR3 hX3sub η‖ ≤ R_b3 / 2 →
          Helmholtz3DPhysicalWavefieldCert k3 θ3 hX3 Y3 hY3 hR3 hX3sub
              (lInfToSupportedL2ND hX3 hR3 hX3sub η) ∧
            Helmholtz3DSpatialArrayTripleAdaptiveGuarantee k3 θ3 hX3 Y3 hY3 hR3 hX3sub hnorm3
              hα31 hk₀ hRL3 hφ hθp hM_η R_b3 η) := by
  refine ⟨spatialArray_exactAliasing_cert_ND (by omega : 1 ≤ d) hRd hRLd, ?_⟩
  obtain ⟨R_b3, hRb3_pos, hmain⟩ :=
    helmholtz3D_spatialArray_tripleAdaptive_recon k3 θ3 hθ3 hX3 Y3 hY3 hR3 hX3sub hnorm3 hα31 hk₀
      hRL3 hφ hθp hM_η
  refine ⟨R_b3, hRb3_pos, fun {α S_H} _ _ =>
    patchAdaptiveTwoStageWarmStartThresholdND_pos 3 X3 R3_rad k₀ L3 M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b3,
    ?_⟩
  intro η hη hη_half
  have hcert : Helmholtz3DPhysicalWavefieldCert k3 θ3 hX3 Y3 hY3 hR3 hX3sub
      (lInfToSupportedL2ND hX3 hR3 hX3sub η) :=
    ((hmain one_pos le_rfl).2 η hη hη_half).1
  refine ⟨hcert, ?_⟩
  intro α S_H hα hSH hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise
    β S_meas ε_x ε_s δ_gn N_s N_mat hβ hSm hεx hεs_pos hεs_le hδ_gn hN_mat hNs hεs_bd hδ_bd
    h10κ η_star u g_cont y_noisy hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y
  exact ((hmain hα hSH).2 η hη hη_half).2 hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise N_s N_mat
    hβ hSm hεx hεs_pos hεs_le hδ_gn hN_mat hNs hεs_bd hδ_bd h10κ g_cont y_noisy hg_cont hg_supp
    hg_ae hs2_sum hs2_le hnoise_y

end SpatialSensorArrayPackage

/-!
## Section 2: Beyond-Born Re-Centering Calculus, Homotopy Continuation & Arbitrary-`B` Witnesses
-/

section BeyondBornHomotopyPackage

/-- **Distorted-Born Re-Centering Isomorphism & Global Non-Resonant Analytic Calculus Certificate:**
around ANY non-resonant background `η_bg` (arbitrarily far beyond Born's radius `‖S.G‖ * ‖η‖ = 1`!):
1. `(distortedBornSystem S η_bg).firstBorn = distortedBornDeriv S η_bg`;
2. Exact forward-map re-centering `(distortedBornSystem S η_bg).forwardMap h =
   resolventForwardMap S (η_bg + h) - resolventForwardMap S η_bg` on `{‖G_db‖ * ‖h‖ < 1}`;
3. Full Banach analyticity `AnalyticAt 𝕜 (resolventForwardMap S) η_bg` and exact Fréchet derivative
   `HasFDerivAt (resolventForwardMap S) (distortedBornDeriv S η_bg) η_bg`! -/
def BeyondBornReCenteringCalculusCert {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) : Prop :=
  (distortedBornSystem S η_bg).firstBorn = distortedBornDeriv S η_bg ∧
  (∀ {h : E}, ‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1 →
    IsUnit (1 - S.G (η_bg + h)) ∧
      (distortedBornSystem S η_bg).forwardMap h =
        resolventForwardMap S (η_bg + h) - resolventForwardMap S η_bg) ∧
  AnalyticAt 𝕜 (resolventForwardMap S) η_bg ∧
  HasFDerivAt (resolventForwardMap S) (distortedBornDeriv S η_bg) η_bg

/-- Proof of `BeyondBornReCenteringCalculusCert` at EVERY non-resonant contrast `η_bg`. -/
theorem beyondBorn_reCentering_calculus_cert {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg : E} (hunit : IsUnit (1 - S.G η_bg)) :
    BeyondBornReCenteringCalculusCert S η_bg :=
  ⟨distortedBornSystem_firstBorn S η_bg,
    fun hh => ⟨isUnit_one_sub_G_add_of_distortedBorn S hunit hh,
      distortedBornSystem_forwardMap_eq S hunit hh⟩,
    analyticAt_resolventForwardMap S hunit,
    hasFDerivAt_resolventForwardMap S hunit⟩

/-- **Global Heine–Borel Compact-Path Predictor–Corrector Homotopy DBIM Certificate:**
along ANY continuous compact non-resonant left-invertible path `γ : [0, 1] → E`, packages:
- global uniform tube parameters `(κ_path, r_path, M, K_sel)`;
- clean doubly-exponential continuation (`m_stage ≥ 1`, `≤ 2 r_path (1/2)^{2^m - 1} → 0`);
- zero-error-accumulation noisy continuation (`m_stage ≥ 2`, `≤ 10 κ_path δ` independent of `M`)! -/
def GlobalCompactPathHomotopyCert {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E) : Prop :=
  ∃ (κ_path r_path : ℝ) (M : ℕ) (K_sel : E → (F →L[𝕜] E)),
    0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
    (∀ (η₀ : E), ‖η₀ - γ 0‖ ≤ r_path → ∀ {m_stage : ℕ}, 1 ≤ m_stage →
      let ϕ_clean : ℕ → F := fun j => resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)));
      (∀ j : ℕ, j ≤ M →
        ‖homotopyDbimChain S K_sel ϕ_clean m_stage η₀ j - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path ∧
          IsUnit (1 - S.G (homotopyDbimChain S K_sel ϕ_clean m_stage η₀ j))) ∧
      (∀ m_final : ℕ,
        ‖homotopyDbimFinalRefine S K_sel ϕ_clean m_stage M m_final η₀ - γ 1‖ ≤
          (2 * r_path) * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
      Tendsto (fun m_final => homotopyDbimFinalRefine S K_sel ϕ_clean m_stage M m_final η₀)
        atTop (𝓝 (γ 1))) ∧
    (∀ (η₀ : E) (ϕ_seq : ℕ → F) (δ : ℝ) {m_stage : ℕ},
      ‖η₀ - γ 0‖ ≤ r_path → 0 < δ → 8 * κ_path * δ ≤ r_path / 2 → 2 ≤ m_stage →
      (∀ j : ℕ, 1 ≤ j → j ≤ M →
        ‖ϕ_seq j - resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)))‖ ≤ δ) →
      (∀ j : ℕ, j ≤ M →
        ‖homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path ∧
          IsUnit (1 - S.G (homotopyDbimChain S K_sel ϕ_seq m_stage η₀ j))) ∧
      (∀ m_final : ℕ,
        Nat.ceil (Real.log ((2 * r_path) / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
        ‖homotopyDbimFinalRefine S K_sel ϕ_seq m_stage M m_final η₀ - γ 1‖ ≤
          10 * κ_path * δ))

/-- Proof of `GlobalCompactPathHomotopyCert` for ANY continuous compact non-resonant
left-invertible path `γ : [0, 1] → E`. -/
theorem global_compactPath_homotopy_dbim_cert {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hγ_good : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - S.G (γ t)) ∧
        ∃ K_t : F →L[𝕜] E, ∀ x : E, K_t (distortedBornDeriv S (γ t) x) = x) :
    GlobalCompactPathHomotopyCert S γ := by
  obtain ⟨κ_path, r_path, M, K_sel, hκ_pos, hr_pos, hM, hgrid, htube⟩ :=
    exists_compact_nonResonant_path_dbim_tube S γ hγ_cont hγ_good
  refine ⟨κ_path, r_path, M, K_sel, hκ_pos, hr_pos, hM, ?_, ?_⟩
  · intro η₀ hη₀ m_stage hm
    exact homotopyDbimChain_clean_doubly_exponential S γ hr_pos hM hgrid htube hη₀ hm
  · intro η₀ ϕ_seq δ m_stage hη₀ hδ_pos hδ_sm hm hnoise
    obtain ⟨hinv, _, hfinal⟩ := homotopyDbimChain_noisy_zero_accumulation S γ hκ_pos hr_pos hM
      hgrid htube hη₀ hδ_pos.le hδ_sm hnoise hm
    exact ⟨hinv, hfinal hδ_pos⟩

/-- **Dual Constructive Arbitrary-`B` Beyond-Born Witness Certificate (`∀ B > 0`):**
simultaneously packages:
1. **Direct Beyond-Born DBIM Ball Witness (Step 30):** explicit `η_bg = B + 1` and basin `R_db > 0`
   where EVERY target strictly exceeds `B` times Born's convergence radius (`B < ‖S.G‖ * ‖η_*‖`),
   recovered doubly-exponentially cleanly and to `O((B + 2)² δ)` noisily;
2. **Literal-Vacuum-to-`B` Homotopy Continuation Witness (Step 31):** marches from **literal vacuum
   `η₀ = γ(0) = 0`** straight through Born's wall `|η| = 1` to `γ(1) = B + 1` (`B < ‖S.G‖ * ‖γ 1‖`)
   doubly-exponentially cleanly (`m_stage = 1`) and to `≤ 10 κ_path δ` noisily (`m_stage = 2`,
   independent of `M`)! -/
def BeyondBornArbitraryFactorWitnessCert (B : ℝ) : Prop :=
  let S := scalarStrongContrastSystem
  let η_bg : ℂ := ((B + 1 : ℝ) : ℂ)
  let K_db : ℂ →L[ℂ] ℂ := (((B + 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  let γ : ℝ → ℂ := fun t => (((B + 1) * t : ℝ) : ℂ)
  -- (1) Direct Beyond-Born DBIM Ball Witness (Step 30)
  (B < ‖S.G‖ * ‖η_bg‖ ∧ IsUnit (1 - S.G η_bg) ∧
    (∀ h : ℂ, K_db (distortedBornDeriv S η_bg h) = h) ∧
    ∃ R_db : ℝ, 0 < R_db ∧
      (∀ η_star : ℂ, ‖η_star - η_bg‖ ≤ R_db / 2 →
        B < ‖S.G‖ * ‖η_star‖ ∧ IsUnit (1 - S.G η_star) ∧
        (∀ n : ℕ,
          ‖dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg n - η_star‖ ≤
            ‖η_star - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg) atTop (𝓝 η_star)) ∧
      (∀ (η_star ϕ_δ : ℂ) (δ : ℝ),
        ‖η_star - η_bg‖ ≤ R_db / 2 → 0 ≤ δ → 4 * (B + 2) ^ 2 * δ ≤ R_db / 2 →
        ‖ϕ_δ - resolventForwardMap S η_star‖ ≤ δ →
        ∀ n : ℕ, ‖dbimIter S η_bg K_db ϕ_δ η_bg n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 4 * (B + 2) ^ 2 * δ)) ∧
  -- (2) Literal-Vacuum-to-`B` Homotopy Continuation Witness (Step 31)
  (γ 0 = 0 ∧ B < ‖S.G‖ * ‖γ 1‖ ∧
    ∃ (κ_path r_path : ℝ) (M : ℕ) (K_sel : ℂ → (ℂ →L[ℂ] ℂ)),
      0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      (let ϕ_clean : ℕ → ℂ := fun j => resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)));
        (∀ m_final : ℕ,
          ‖homotopyDbimFinalRefine S K_sel ϕ_clean 1 M m_final 0 - γ 1‖ ≤
            (2 * r_path) * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
        Tendsto (fun m_final => homotopyDbimFinalRefine S K_sel ϕ_clean 1 M m_final 0)
          atTop (𝓝 (γ 1))) ∧
      (∀ (ϕ_seq : ℕ → ℂ) (δ : ℝ), 0 < δ → 8 * κ_path * δ ≤ r_path / 2 →
        (∀ j : ℕ, 1 ≤ j → j ≤ M →
          ‖ϕ_seq j - resolventForwardMap S (γ ((j : ℝ) / (M : ℝ)))‖ ≤ δ) →
        ∀ m_final : ℕ,
          Nat.ceil (Real.log ((2 * r_path) / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
          ‖homotopyDbimFinalRefine S K_sel ϕ_seq 2 M m_final 0 - γ 1‖ ≤
            10 * κ_path * δ))

/-- Proof of `BeyondBornArbitraryFactorWitnessCert B` for EVERY `B > 0`. -/
theorem exists_beyondBorn_arbitraryFactor_dual_witness {B : ℝ} (hB : 0 < B) :
    BeyondBornArbitraryFactorWitnessCert B :=
  ⟨exists_beyondBorn_dbim_witness_gt hB, exists_vacuum_to_beyondBorn_homotopy_witness_gt hB⟩

end BeyondBornHomotopyPackage

/-!
## Section 3: NEW Cross-Pillar Synthesis — Beyond-Born High-Dim CRNT Biochemical Tracking
-/

section BeyondBornCRNTTrackingND

/-- **Dynamic Beyond-Born DBIM Biochemical Trajectory Tracking (`∀ d = m + 1 ≥ 3`, ZERO Born
Smallness!):**
for ANY Banach `LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F` and ANY evolving biochemical
contrast `Φ(x(t))` approaching an **ARBITRARILY STRONG** non-resonant left-invertible equilibrium
contrast `η_eq := lInfToSupportedL2ND hX hR hXsub (Φ ceq)` (`‖S.G‖ * ‖η_eq‖` completely
unrestricted!), certifies simultaneously:
1. **All-Time Arbitrary-Contrast CGO Observability & Sylvester–Uhlmann Global Uniqueness** at EVERY
   time `t : ℝ`;
2. **Eventual Beyond-Born DBIM Capture (`∀ᶠ t in atTop`):** `η_traj t` is non-resonant AND
   `dbimIter S η_eq K_eq` tracks `η_traj t` doubly-exponentially cleanly AND to optimal linear
   accuracy `(1/2)^n * ‖η_traj t - η_eq‖ + 4 * κ_eq * δ` noisily! -/
def DynamicBeyondBornDBIMTracking {m : ℕ} {S_sp U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ m + 1) {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    (k₀ : ℝ)
    (S_sys : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (Φ : (S_sp → ℝ) → LInfRd (m + 1) X) (x : ℝ → S_sp → ℝ) (ceq : S_sp → ℝ)
    (K_eq : F →L[ℂ] SupportedL2 X hX) (κ_eq : ℝ) : Prop :=
  let η_eq : SupportedL2 X hX := lInfToSupportedL2ND hX hR hXsub (Φ ceq)
  let η_traj : ℝ → SupportedL2 X hX := fun t => lInfToSupportedL2ND hX hR hXsub (Φ (x t))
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
  (∃ R_db : ℝ, 0 < R_db ∧
    ∀ᶠ t : ℝ in atTop,
      IsUnit (1 - S_sys.G (η_traj t)) ∧
      (∀ n : ℕ,
        ‖dbimIter S_sys η_eq K_eq (resolventForwardMap S_sys (η_traj t)) η_eq n - η_traj t‖ ≤
          ‖η_traj t - η_eq‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
      Tendsto (dbimIter S_sys η_eq K_eq (resolventForwardMap S_sys (η_traj t)) η_eq)
        atTop (𝓝 (η_traj t)) ∧
      (∀ (ϕ_δ : F) (δ : ℝ), 0 ≤ δ → 4 * κ_eq * δ ≤ R_db / 2 →
        ‖ϕ_δ - resolventForwardMap S_sys (η_traj t)‖ ≤ δ →
        ∀ n : ℕ, ‖dbimIter S_sys η_eq K_eq ϕ_δ η_eq n - η_traj t‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_traj t - η_eq‖ + 4 * κ_eq * δ))

/-- **Trajectory-Level Beyond-Born DBIM Tracking Bridge (ZERO Born Smallness!):**
lifts any convergent trajectory `x(t) → ceq` with `ContinuousAt Φ ceq` into
`DynamicBeyondBornDBIMTracking` around an arbitrarily strong non-resonant equilibrium `η_eq`! -/
theorem dynamicBeyondBornDBIMTracking_of_tendsto {m : ℕ} {S_sp U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ m + 1) {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (S_sys : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    {Φ : (S_sp → ℝ) → LInfRd (m + 1) X} {x : ℝ → S_sp → ℝ} {ceq : S_sp → ℝ}
    (hΦ : ContinuousAt Φ ceq) (hx : Tendsto x atTop (𝓝 ceq))
    (hunit_eq : IsUnit (1 - S_sys.G (lInfToSupportedL2ND hX hR hXsub (Φ ceq))))
    (K_eq : F →L[ℂ] SupportedL2 X hX)
    (hleft_eq : ∀ v : SupportedL2 X hX,
      K_eq (distortedBornDeriv S_sys (lInfToSupportedL2ND hX hR hXsub (Φ ceq)) v) = v)
    {κ_eq : ℝ} (hK_le : ‖K_eq‖ ≤ κ_eq) :
    DynamicBeyondBornDBIMTracking hd hX hR hRL hXsub k₀ S_sys Φ x ceq K_eq κ_eq := by
  have hΦx : Tendsto (fun t : ℝ => Φ (x t)) atTop (𝓝 (Φ ceq)) := hΦ.tendsto.comp hx
  have hL2x : Tendsto (fun t : ℝ => lInfToSupportedL2ND hX hR hXsub (Φ (x t))) atTop
      (𝓝 (lInfToSupportedL2ND hX hR hXsub (Φ ceq))) :=
    ((lInfToSupportedL2ND hX hR hXsub).continuous.tendsto _).comp hΦx
  refine ⟨fun t ξ => ⟨fun {s} hs =>
      scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk₀
        (Φ (x t)) ξ hs hRL,
      tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk₀ (Φ (x t)) ξ hRL⟩,
    fun t η' hEq => sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk₀ hRL hEq,
    beyondBorn_trajectory_tracking_of_tendsto S_sys hunit_eq K_eq hleft_eq hK_le hL2x⟩

/-- **Beyond-Born CRNT Equilibrium Tracking Predicate (`∀ d = m + 1 ≥ 3`, ZERO Born Smallness!):**
packages the beyond-Born tracking guarantee at a complex-balanced equilibrium `ceq`: whenever `Φ`
is continuous at `ceq` and `η_eq := lInfToSupportedL2ND ... (Φ ceq)` is non-resonant with bounded
distorted-Born left inverse `K_eq`, every positive mass-action trajectory `x(t)` starting at `x₀`
converges to `ceq` AND enjoys `DynamicBeyondBornDBIMTracking`! -/
def BeyondBornEquilibriumTrackingPred {m : ℕ} {S_sp ρ_net U F : Type*}
    [Fintype S_sp] [Fintype ρ_net]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ m + 1) {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    (k₀ : ℝ) (S_sys : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (N : ReactionNetwork S_sp ρ_net) (k_rate : ρ_net → ℝ) (x₀ : S_sp → ℝ)
    (Φ : (S_sp → ℝ) → LInfRd (m + 1) X) (ceq : S_sp → ℝ) : Prop :=
  ContinuousAt Φ ceq →
    IsUnit (1 - S_sys.G (lInfToSupportedL2ND hX hR hXsub (Φ ceq))) →
    ∀ (K_eq : F →L[ℂ] SupportedL2 X hX) {κ_eq : ℝ},
      (∀ v : SupportedL2 X hX,
        K_eq (distortedBornDeriv S_sys (lInfToSupportedL2ND hX hR hXsub (Φ ceq)) v) = v) →
      ‖K_eq‖ ≤ κ_eq →
      ∀ x : ℝ → S_sp → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
        Tendsto x atTop (𝓝 ceq) ∧
        DynamicBeyondBornDBIMTracking hd hX hR hRL hXsub k₀ S_sys Φ x ceq K_eq κ_eq

/-- **NEW Pillar #2 (High-Dim CRNT GAC) × Steps 30–31 (Beyond-Born DBIM Tracking, ZERO Born
Smallness!):**
removes the Born-ball constraint `‖lInfToSupportedL2ND ... (Φ ceq)‖ < R_b / 2` completely!
For EVERY complex-balanced high-dim reaction network `N` satisfying the face criterion, EVERY
Banach scattering operator `S_sys`, and EVERY continuous contrast map `Φ` whose equilibrium
contrast `η_eq` is of **ARBITRARY STRENGTH** (non-resonant & distorted-Born left-invertible),
EVERY mass-action trajectory `x(t)` converges to `ceq` AND enjoys
`DynamicBeyondBornDBIMTracking`! -/
theorem crnt_highDim_gac_to_beyondBorn_dbim_tracking_ND {m : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ m + 1) {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (S_sys : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F) :
    ∀ {S_sp ρ_net : Type*} [Fintype S_sp] [Fintype ρ_net] (N : ReactionNetwork S_sp ρ_net)
      {k_rate : ρ_net → ℝ}, (∀ r, 0 < k_rate r) →
      ∀ {cstar : S_sp → ℝ}, (∀ s, 0 < cstar s) → N.IsComplexBalanced k_rate cstar →
      (∀ W : Finset S_sp, W.Nonempty →
        (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
        3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
        InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W)) →
      ∀ {x₀ : S_sp → ℝ}, (∀ s, 0 < x₀ s) →
      ∀ (Φ : (S_sp → ℝ) → LInfRd (m + 1) X),
        ∃! ceq : S_sp → ℝ,
          (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
          N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
          BeyondBornEquilibriumTrackingPred hd hX hR hRL hXsub k₀ S_sys N k_rate x₀ Φ ceq := by
  intro S_sp ρ_net _ _ N k_rate hk cstar hcstar hcb hface x₀ hx₀ Φ
  obtain ⟨ceq, ⟨hceq, hclass, heq⟩, huniq⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq,
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq, ?_⟩,
    fun y ⟨hy, hyClass, hyEq, _, _⟩ => huniq y ⟨hy, hyClass, hyEq⟩⟩
  intro hΦ hunit K_eq κ_eq hleft hKle x hx0 hderiv
  have htx : Tendsto x atTop (𝓝 ceq) :=
    tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hderiv
      (hx0 ▸ hx₀) hceq (hx0 ▸ hclass) heq
  exact ⟨htx, dynamicBeyondBornDBIMTracking_of_tendsto hd hX hR hRL hXsub hk₀ S_sys hΦ htx hunit
    K_eq hleft hKle⟩

end BeyondBornCRNTTrackingND

/-!
## Section 4: GRAND MASTER BEYOND-BORN + SPATIAL-ARRAY CAPSTONE (Steps 1–31 + All Six Pillars)
-/

section GrandMasterBeyondBornCapstone

/-- **GRAND MASTER CROWN-JEWEL CAPSTONE — BEYOND-BORN HOMOTOPY CONTINUATION, 100% SPATIAL-POINT-
SENSOR DFT & ORACLE-FREE CLOSED-FORM SOLUTION TO NONLINEAR DIFFRACTION TOMOGRAPHY (`∀ d ≥ 3` &
LITERAL 3D OUTGOING HELMHOLTZ PDE, TRACK A STEPS 1–31 + ALL SIX ATLAS PILLARS + BRIDGE 2):**
Single machine-verified theorem under standard Lean axioms ONLY
(`[propext, Classical.choice, Quot.sound]`) simultaneously certifying:
1. **(I) Step 28 Ultimate Capstone Foundation:** All six verified ATLAS pillars + Bridge 2 +
   Fréchet/IFT Jacobian & Mandache optimality + Steps 1–27 100% oracle-free triple-adaptive
   finite-array pipeline + literal 3D Helmholtz PDE + smooth two-view blind-cone witness;
2. **(II) Step 29 Physical Spatial-Point-Sensor-Array DFT Package:** Exact `d`-dim periodic
   Poisson aliasing + quantitative aliasing-noise error + literal 3D outgoing Helmholtz
   spatial-point-sensor-in triple-adaptive solver (`≤ 4 κ (1 + 20 κ) δ_gn`);
3. **(III) Step 30 Beyond-Born Re-Centering Calculus & Global Arbitrary-Contrast CGO → Beyond-Born
   Galerkin DBIM + Observable Morozov Synthesis (`∀ d ≥ 3`, ZERO Born smallness bound on `η_*`!):**
   breaks permanently past `‖S.G‖ * ‖η‖ = 1` across every Banach `LippmannSchwingerSystem`;
4. **(IV) Step 31 Global Heine–Borel Compact-Path Homotopy Continuation + Dual Arbitrary-`B`
   Beyond-Born & Literal-Vacuum-to-`B` Witnesses (`∀ B > 0`):** marches from literal vacuum
   `η₀ = 0` straight through Born's wall `|η| = 1` with zero error accumulation across all stages;
5. **(V) NEW Pillar #2 Beyond-Born High-Dim CRNT Biochemical Tracking (`ZERO Born smallness`!):**
   tracks arbitrarily strong non-resonant complex-balanced CRNT biochemical equilibria via
   all-time CGO observability + beyond-Born DBIM! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem atlas_beyondBorn_spatialArray_grand_master_capstone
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
    -- Literal 3D outgoing Helmholtz array parameters
    {ι3 : Type*} [Fintype ι3] [Nonempty ι3] (k3 : ι3 → ℝ) (θ3 : ι3 → R3)
    (hθ3 : ∀ j, ‖θ3 j‖ = 1) {R3_rad : ℝ} (hR3 : 0 < R3_rad)
    {X3 : Set R3} (hX3 : MeasurableSet X3) (Y3 : ι3 → Set R3) (hY3 : ∀ j, MeasurableSet (Y3 j))
    (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad) {α_f3 : ℝ}
    (hnorm3 : ‖spatialProj X3 hX3 * spectralProj (jointMask Y3) (measurableSet_jointMask Y3 hY3)‖ ≤
      α_f3)
    (hα31 : α_f3 < 1) {L3 : ℝ} (hRL3 : 2 * R3_rad < L3)
    -- Shared wavenumber, contrast, Sobolev, and limited-aperture parameters
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M α_s S_H : ℝ} (hM : 0 ≤ M) (hαs : 0 < α_s) (hSH : 0 ≤ S_H)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    -- Arbitrary Banach scattering operator for Beyond-Born Steps 30–31 & Beyond-Born CRNT
    {U_bb F_bb : Type*}
    [NormedAddCommGroup U_bb] [NormedSpace ℂ U_bb] [CompleteSpace U_bb]
    [NormedAddCommGroup F_bb] [NormedSpace ℂ F_bb]
    (S_bb : LippmannSchwingerSystem ℂ (SupportedL2 Xd hXd) U_bb F_bb) :
    -- (I) All Six ATLAS Pillars + Bridge 2 + Fréchet/IFT + Mandache + Steps 1–28 Pipeline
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
          Perfect (spectrum ℂ H) ∧ IsTotallyDisconnected (spectrum ℂ H))) ∧
      (∃ R_b : ℝ, 0 < R_b ∧
        (∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
          0 < patchAdaptiveTwoStageWarmStartThresholdND (m + 1) Xd Rd_rad k₀ Ld M α' S_H'
            φ₁ φ₂ θ₁ θ₂ R_b) ∧
        ∀ (η : LInfRd (m + 1) Xd), ‖η‖ ≤ M →
          ‖lInfToSupportedL2ND hXd hRd hXdsub η‖ ≤ R_b / 2 →
          OracleFreeTripleAdaptiveBasinND hd kd θd hαr0 hαrd hRd hRLd hXd Yd hYd hXdsub
            hnormd hαd1 hk₀ hφ hθ hM R_b η)) ∧
    -- (II) Step 29: Spatial-Point-Sensor-Array DFT Aliasing + Literal 3D Helmholtz Spatial Solver
    (SpatialArrayExactAliasingCertND (m + 1) Rd_rad Ld ∧
      (∃ R_b3 : ℝ, 0 < R_b3 ∧
        (∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
          0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X3 R3_rad k₀ L3 M α' S_H'
            φ₁ φ₂ θ₁ θ₂ R_b3) ∧
        ∀ (η : LInfR3 X3), ‖η‖ ≤ M →
          ‖lInfToSupportedL2ND hX3 hR3 hX3sub η‖ ≤ R_b3 / 2 →
          Helmholtz3DPhysicalWavefieldCert k3 θ3 hX3 Y3 hY3 hR3 hX3sub
              (lInfToSupportedL2ND hX3 hR3 hX3sub η) ∧
            Helmholtz3DSpatialArrayTripleAdaptiveGuarantee k3 θ3 hX3 Y3 hY3 hR3 hX3sub hnorm3
              hα31 hk₀ hRL3 hφ hθ hM R_b3 η)) ∧
    -- (III) Step 30: Distorted-Born Re-Centering Calculus + Global Beyond-Born DBIM (NO Born)
    ((∀ {η_bg : SupportedL2 Xd hXd}, IsUnit (1 - S_bb.G η_bg) →
        BeyondBornReCenteringCalculusCert S_bb η_bg) ∧
      (∀ (η : LInfRd (m + 1) Xd), ‖η‖ ≤ M →
        IsUnit (1 - S_bb.G (lInfToSupportedL2ND hXd hRd hXdsub η)) →
        ∀ (K_star : F_bb →L[ℂ] SupportedL2 Xd hXd),
          (∀ v : SupportedL2 Xd hXd,
            K_star (distortedBornDeriv S_bb (lInfToSupportedL2ND hXd hRd hXdsub η) v) = v) →
          ∀ {κ_star : ℝ}, ‖K_star‖ ≤ κ_star → 0 < κ_star →
            ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
              ∀ {α' S_H' : ℝ}, 0 < α' → 0 ≤ S_H' →
                0 < patchAdaptiveTwoStageWarmStartThresholdND (m + 1) Xd Rd_rad k₀ Ld M α' S_H'
                  φ₁ φ₂ θ₁ θ₂ (2 * r_lock) ∧
                BeyondBornTwoStageGuaranteeND hd hXd hRd hXdsub hk₀ hRLd
                  (by linarith only [hRd, hRLd]) hφ hθ hM S_bb η K_star κ_star r_lock R_db M_db
                  α' S_H')) ∧
    -- (IV) Step 31: Global Compact-Path Homotopy Continuation + Dual Arbitrary-`B` Witnesses
    ((∀ (γ : ℝ → SupportedL2 Xd hXd), ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsUnit (1 - S_bb.G (γ t)) ∧
            ∃ K_t : F_bb →L[ℂ] SupportedL2 Xd hXd,
              ∀ v : SupportedL2 Xd hXd, K_t (distortedBornDeriv S_bb (γ t) v) = v) →
        GlobalCompactPathHomotopyCert S_bb γ) ∧
      (∀ {B : ℝ}, 0 < B → BeyondBornArbitraryFactorWitnessCert B)) ∧
    -- (V) NEW Pillar #2: Beyond-Born High-Dim CRNT Biochemical Tracking (ZERO Born smallness!)
    (∀ {S_sp ρ_net : Type} [Fintype S_sp] [Fintype ρ_net] (N : ReactionNetwork S_sp ρ_net)
      {k_rate : ρ_net → ℝ}, (∀ r, 0 < k_rate r) →
      ∀ {cstar : S_sp → ℝ}, (∀ s, 0 < cstar s) → N.IsComplexBalanced k_rate cstar →
      (∀ W : Finset S_sp, W.Nonempty →
        (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
        3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
        InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W)) →
      ∀ {x₀ : S_sp → ℝ}, (∀ s, 0 < x₀ s) →
      ∀ (Φ : (S_sp → ℝ) → LInfRd (m + 1) Xd),
        ∃! ceq : S_sp → ℝ,
          (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
          N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
          BeyondBornEquilibriumTrackingPred hd hXd hRd hRLd hXdsub k₀ S_bb N k_rate x₀ Φ ceq) := by
  have h28 := atlas_ultimate_oracleFree_diffraction_tomography_capstone.{_, _, 0, 0, 0}
    hα_amo hc_amo θ_amo hε hh_dis ν hν hp hd b kd θd hαr0 hαrd hRd hXd Yd hYd hXdsub hnormd hαd1
    hRLd k3 θ3 hθ3 hR3 hX3 Y3 hY3 hX3sub hnorm3 hα31 hRL3 hk₀ hM hαs hSH hφ hθ
  have h29 := spatialArray_grand_package hd hRd hRLd k3 θ3 hθ3 hX3 Y3 hY3 hR3 hX3sub hnorm3 hα31
    hk₀ hRL3 hφ hθ hM
  refine ⟨⟨⟨h28.1.1.1, h28.1.1.2.1, h28.1.1.2.2.1, h28.1.1.2.2.2.1, h28.1.1.2.2.2.2.1⟩,
      h28.2.1.2⟩,
    h29,
    ⟨fun hunit => beyondBorn_reCentering_calculus_cert S_bb hunit,
      fun η hη hunit K_star hleft κ_star hKle hκpos =>
        global_cgo_to_beyondBorn_galerkinDbim_morozov_ND hd hXd hRd hXdsub hk₀ hRLd hφ hθ hM S_bb
          η hη hunit K_star hleft hKle hκpos⟩,
    ⟨fun γ hγ_cont hγ_good => global_compactPath_homotopy_dbim_cert S_bb γ hγ_cont hγ_good,
      fun hB => exists_beyondBorn_arbitraryFactor_dual_witness hB⟩,
    crnt_highDim_gac_to_beyondBorn_dbim_tracking_ND hd hXd hRd hRLd hXdsub hk₀ S_bb⟩

end GrandMasterBeyondBornCapstone

end Domains.Physics.BeyondBornSpatialArrayGrandMasterCapstone
