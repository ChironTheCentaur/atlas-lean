/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Domains.Physics.AllPillarTomographyConvergence
public import Domains.Physics.SpectralQuasiconformalBridge
public import MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
public import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
public import MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND

/-!
# Grand ATLAS × Closed-Form Nonlinear Diffraction Tomography Domain Capstone

This flagship `Domains/Physics/` unification module bridges **all six verified ATLAS pillars**,
**Bridge 2** (Spectral–Quasiconformal–Fock–Anderson), and the **entire Track A closed-form
nonlinear diffraction tomography spine** (`d = 2`, `d = 3`, and every `d ≥ 3`) under standard Lean
axioms ONLY (`[propext, Classical.choice, Quot.sound]`):

## Main Results

1. **All-Dimension (`d ≥ 3`) Live CRNT-Coupled Two-Regime Hybrid Born–CGO Tomography (`Sec. 1`):**
   - `cube_subset_closedBall_sqrtD`: `X ⊆ [-1, 1]^d ⇒ X ⊆ closedBall 0 (√d)` for every `d : ℕ`.
   - `gladstoneDaleContrastLInfND` & `continuous_gladstoneDaleContrastLInfND`: continuous `L^∞(X)`
     Gladstone–Dale linear refractive-index coupling `c ↦ ∑ s, (α_s c_s) φ_s` in arbitrary
     dimension `d`.
   - `DynamicHybridNDTracking` & `dynamicHybridNDTracking_of_tendsto`: upgrades 3D single-regime
     Born tracking (`DynamicHelmholtz3DTracking`) to **all-time arbitrary-contrast `d`-dim CGO
     (`S^{d-1} ↔ S^{d-1}_ℂ`) + asymptotic optimal-linear multi-angle FUP Born** tracking:
     - **At EVERY time `t : ℝ`** (even for arbitrarily strong initial biochemical transients far
       beyond the Born convergence radius!), the continued `d`-dim scattering amplitude on
       `S^{d-1}_ℂ` equals `cgoScatteringTransformND`, recovers `𝓕(1_X Φ(x(t)))` identically as
       `s → ∞`, and uniquely determines `Φ(x(t))` in `L^∞(X)`;
     - **Eventually as `t → ∞`** (`∀ᶠ t in atTop`), whenever the equilibrium contrast `Φ(ceq)`
       lies in `IsInBornRegimeND`, the live trajectory automatically transitions into the
       multi-angle FUP-preconditioned Born regime with exact `O(n²)` closed-form recovery,
       optimal `O(δ)` linear noisy stability (strictly beating the Mandache logarithmic barrier),
       and `L²(ℝᵈ)` convergence of the live reconstructions to `Φ(ceq)`.
   - `crnt_highDim_gac_to_hybridND_tomography` & `crnt_finrank_le_four_to_hybridND_tomography`:
     couples **Pillar #2** (High-Dim CRNT Global Attractor Conjecture in arbitrary stoichiometric
     dimension `d_S ≥ 4`) + **Pillar #6B** (Cohen FUP in `ℝ^{m+1}`) + **Track A**
     (`BornCGOHybridTomographyND` + `ScatteringAmplitudeToCGOND`).
2. **Complete Multi-Modality & Minimax-Optimal Tomography Spine Bundle (`Section 2`):**
   - `complete_nonlinear_diffraction_tomography_spine_bundle`: unifies the `d ≥ 2` Master
     Unification (`GlobalNonlinearDiffractionTomography`), `d ≥ 3` physical `S^{d-1} ↔ S^{d-1}_ℂ`
     + Herglotz + `2d`-face `∂Q_L` DtN duality (`ScatteringAmplitudeToCGOND`), all-`d ≥ 3`
     hybrid Born–CGO & smooth super-Ewald separation (`BornCGOHybridTomographyND`), and all-`d ≥ 3`
     Alessandrini–Mandache minimax optimality of logarithmic stability
     (`MandacheLogStabilityOptimalityND`).
3. **Ultimate ATLAS Six-Pillars × Closed-Form Nonlinear Diffraction Tomography Grand Capstone
   (`Section 3`):**
   - `atlas_six_pillars_closedForm_nonlinear_diffraction_tomography_grand_capstone`: single
     machine-verified theorem simultaneously certifying all six ATLAS pillars, all four rungs of
     Bridge 2, live `d ≥ 3` CRNT-coupled two-regime hybrid tomography, complete `d ≥ 2` closed-form
     nonlinear diffraction tomography across both `S^{d-1}` far-field and `∂Q_L` boundary-DtN
     modalities, and sharp Alessandrini–Mandache minimax optimality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Domains.Physics.NonlinearDiffractionTomographyGrandCapstone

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
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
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
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted

/-! ### Section 1: All-Dimension (`d ≥ 3`) Live CRNT-Coupled Hybrid Born–CGO Tomography -/

section LiveCRNTHybridND

/-- Every subset of the `d`-dimensional unit cube `[-1, 1]^d` lies inside `closedBall 0 (√d)`. -/
theorem cube_subset_closedBall_sqrtD {d : ℕ} {X : Set (Rd d)} (hXcube : X ⊆ cube (-1) 1) :
    X ⊆ Metric.closedBall (0 : Rd d) (Real.sqrt (d : ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have hi := hXcube hx i (Set.mem_univ i)
        change (-1 : ℝ) ≤ x i ∧ x i ≤ 1 at hi
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hi.1, hi.2]
    _ = (d : ℝ) := by simp

/-- All-dimension `L^∞(X)` Gladstone–Dale refractive-index contrast coupling: a finite-species
concentration vector `c : S → ℝ` induces `Φ(c) = ∑ s : S, (α s * c s : ℂ) • φ s ∈ LInfRd d X`. -/
def gladstoneDaleContrastLInfND {d : ℕ} {S : Type*} [Fintype S] {X : Set (Rd d)}
    (α : S → ℝ) (φ : S → LInfRd d X) (c : S → ℝ) : LInfRd d X :=
  ∑ s : S, (((α s * c s : ℝ) : ℂ)) • φ s

theorem continuous_gladstoneDaleContrastLInfND {d : ℕ} {S : Type*} [Fintype S] {X : Set (Rd d)}
    (α : S → ℝ) (φ : S → LInfRd d X) :
    Continuous (gladstoneDaleContrastLInfND α φ) := by
  classical
  unfold gladstoneDaleContrastLInfND
  have hterm : ∀ s : S,
      Continuous (fun c : S → ℝ => (((α s * c s : ℝ) : ℂ)) • φ s) := fun s =>
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply s))).smul
      continuous_const
  suffices ∀ t : Finset S,
      Continuous (fun c : S → ℝ => ∑ s ∈ t, (((α s * c s : ℝ) : ℂ)) • φ s) from
    this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- **All-Dimension (`d = m + 1 ≥ 3`) Live Two-Regime Hybrid Born–CGO Tracking Predicate:**
Certifies simultaneous **all-time arbitrary-contrast CGO recovery** and **asymptotic optimal-linear
multi-angle Born–FUP tracking** for a dynamical trajectory `x : ℝ → S → ℝ` converging to `ceq`
under a bounded contrast coupling `Φ : (S → ℝ) → LInfRd (m + 1) X`:
1. **All-Time Global `S^{d-1} ↔ S^{d-1}_ℂ` CGO Recovery (`∀ t : ℝ`):** Even when initial transient
   concentrations `x(t)` are arbitrarily large (far outside the Born radius), at EVERY time `t`
   and EVERY frequency `ξ ∈ ℝᵈ`, the complex-angle scattering amplitude on `S^{d-1}_ℂ` equals the
   `d`-dim Faddeev–Hähner CGO transform identically, converges to `𝓕(1_X Φ(x(t)))((2π)⁻¹ • ξ)` as
   `s → ∞`, and uniquely determines `Φ(x(t))` in `L^∞(X)`;
2. **Asymptotic Born–FUP Transition (`∀ᶠ t in atTop`):** Eventually for all `t`, `Φ(x(t))` enters
   `IsInBornRegimeND`, is recovered **identically in closed form** by the `O(n²)` multi-angle FUP
   Inverse Born Series, and enjoys optimal `O(δ)` linear doubly-truncated noisy stability;
3. **Equilibrium Recovery & `L²(ℝᵈ)` Convergence:** `Φ(ceq)` is recovered identically by BOTH
   engines, and the live closed-form Born–FUP reconstructions converge to `contrastExtL2ND (Φ ceq)`
   in `L²(ℝᵈ)` as `t → ∞`. -/
def DynamicHybridNDTracking {m : ℕ} {S ι : Type*} [Fintype ι] (hd : 3 ≤ m + 1)
    (k : ι → ℝ) (θ : ι → Rd (m + 1)) {α_r R L : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    {α_fup : ℝ} (ρ : ℝ)
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) (k₀ : ℝ) (Φ : (S → ℝ) → LInfRd (m + 1) X)
    (x : ℝ → S → ℝ) (ceq : S → ℝ) : Prop :=
  let Sys := multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY hXsub
  let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
  -- (1) All-time (arbitrary transient amplitude!) global S^{d-1}_ℂ CGO recovery & uniqueness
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
  -- (2) Asymptotic transition into exact O(n²) Born–FUP recovery & O(δ) linear noisy stability
  (∀ᶠ t : ℝ in atTop,
    IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ (Φ (x t)) ∧
    Sys.invBornSum K (Sys.forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ (x t)))) =
      lInfToSupportedL2ND hX hR hXsub (Φ (x t)) ∧
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R (m + 1)), 0 < δ → δ < δ₀ →
        ‖ϕ_δ - Sys.forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ (x t)))‖ ≤ δ →
        ‖invBornPartialSum Sys
            (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) -
          lInfToSupportedL2ND hX hR hXsub (Φ (x t))‖ ≤ C_opt * δ) ∧
  -- (3) Equilibrium recovery & L²(ℝᵈ) convergence of live Born–FUP reconstructions
  Sys.invBornSum K (Sys.forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ ceq))) =
    lInfToSupportedL2ND hX hR hXsub (Φ ceq) ∧
  Tendsto
    (fun t : ℝ =>
      (Sys.invBornSum K (Sys.forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ (x t)))) :
        L2R (m + 1)))
    atTop (𝓝 (contrastExtL2ND hX hR hXsub (Φ ceq)))

/-- **Core All-Dimension (`d ≥ 3`) Dynamic Hybrid Tracking Bridge:**
Whenever a trajectory `x(t) → ceq`, a contrast coupling `Φ : (S → ℝ) → LInfRd (m + 1) X` is
continuous at `ceq`, and `Φ ceq` lies strictly inside `IsInBornRegimeND`, the trajectory enjoys
exact all-time global `S^{d-1}_ℂ` CGO recovery AND asymptotic optimal-linear multi-angle Born–FUP
tracking (`DynamicHybridNDTracking`). -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem dynamicHybridNDTracking_of_tendsto {m : ℕ} {S ι : Type*} [Fintype ι] (hd : 3 ≤ m + 1)
    (k : ι → ℝ) (θ : ι → Rd (m + 1)) {α_r R L : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R)
    {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {Φ : (S → ℝ) → LInfRd (m + 1) X} {x : ℝ → S → ℝ} {ceq : S → ℝ}
    (hΦ : ContinuousAt Φ ceq) (hx : Tendsto x atTop (𝓝 ceq))
    (hBornEq : IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ (Φ ceq)) :
    DynamicHybridNDTracking hd k θ hαr0 hαrd hR hRL hX Y hY hXsub ρ hnorm hα1 k₀ Φ x ceq := by
  unfold DynamicHybridNDTracking
  dsimp only
  have hΦx : Tendsto (fun t : ℝ => Φ (x t)) atTop (𝓝 (Φ ceq)) := hΦ.tendsto.comp hx
  have hL2x : Tendsto (fun t : ℝ => lInfToSupportedL2ND hX hR hXsub (Φ (x t))) atTop
      (𝓝 (lInfToSupportedL2ND hX hR hXsub (Φ ceq))) :=
    ((lInfToSupportedL2ND hX hR hXsub).continuous.tendsto _).comp hΦx
  have hnorm_t : Tendsto
      (fun t : ℝ => maxWavenumber k ^ 2 * rieszKernelConst (m + 1) α_r R *
        ‖lInfToSupportedL2ND hX hR hXsub (Φ (x t))‖)
      atTop (𝓝 (maxWavenumber k ^ 2 * rieszKernelConst (m + 1) α_r R *
        ‖lInfToSupportedL2ND hX hR hXsub (Φ ceq)‖)) :=
    hL2x.norm.const_mul _
  have hev_born : ∀ᶠ t : ℝ in atTop,
      IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ (Φ (x t)) :=
    hnorm_t.eventually (gt_mem_nhds hBornEq)
  have hev_rec : ∀ᶠ t : ℝ in atTop,
      IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ (Φ (x t)) ∧
      (multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY hXsub).invBornSum
          (multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1))
          ((multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY
              hXsub).forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ (x t)))) =
        lInfToSupportedL2ND hX hR hXsub (Φ (x t)) ∧
      ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R (m + 1)), 0 < δ → δ < δ₀ →
          ‖ϕ_δ - (multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY
              hXsub).forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ (x t)))‖ ≤ δ →
          ‖invBornPartialSum
              (multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY hXsub)
              (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ)) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) -
            lInfToSupportedL2ND hX hR hXsub (Φ (x t))‖ ≤ C_opt * δ := by
    filter_upwards [hev_born] with t ht
    obtain ⟨hexact, hnoisy⟩ :=
      multiAngle_rieszND_exact_and_noisy_optimal_rate (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR
        hX Y hY hXsub hnorm hα0 hα1 hρ0 hρ1 ht
    exact ⟨ht, hexact, hnoisy⟩
  have heq_rec :
      (multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY hXsub).invBornSum
          (multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1))
          ((multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY
              hXsub).forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ ceq))) =
        lInfToSupportedL2ND hX hR hXsub (Φ ceq) :=
    (multiAngle_rieszND_exact_and_noisy_optimal_rate (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR
      hX Y hY hXsub hnorm hα0 hα1 hρ0 hρ1 hBornEq).1
  have hval_tend : Tendsto
      (fun t : ℝ => (lInfToSupportedL2ND hX hR hXsub (Φ (x t)) : L2R (m + 1)))
      atTop (𝓝 (contrastExtL2ND hX hR hXsub (Φ ceq))) :=
    (continuous_subtype_val.tendsto _).comp hL2x
  have hrec_tend : Tendsto
      (fun t : ℝ =>
        ((multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY hXsub).invBornSum
            (multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1))
            ((multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) k θ hαr0 hαrd hR hX Y hY
                hXsub).forwardMap (lInfToSupportedL2ND hX hR hXsub (Φ (x t)))) :
          L2R (m + 1)))
      atTop (𝓝 (contrastExtL2ND hX hR hXsub (Φ ceq))) := by
    refine hval_tend.congr' ?_
    filter_upwards [hev_rec] with t ht
    exact congrArg Subtype.val ht.2.1.symm
  refine ⟨fun t ξ => ⟨fun {s} hs =>
      scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk₀
        (Φ (x t)) ξ hs hRL,
      tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk₀ (Φ (x t)) ξ hRL⟩,
    fun t η' hEq => sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk₀ hRL hEq,
    hev_rec, heq_rec, hrec_tend⟩

/-- **Pillar #2 (High-Dim CRNT GAC) × Pillar #6B (Cohen FUP in `ℝ^{m+1}`) × Track A (All-Dim
`d ≥ 3` Two-Regime Hybrid Born–CGO Tomography):**
For every spatial dimension `d = m + 1 ≥ 3` and every porosity `ν > 0`, there exist FUP exponents
`β, C, h₀ > 0` such that for EVERY subcritical scale `h ∈ (0, h₀)`, EVERY `ν`-ball-porous
scatterer `X ⊆ [-1, 1]^d`, EVERY multi-angle mask family `Y : ι → Set (Rd d)` whose joint mask
`⋂ j, Y j` is `ν`-line-porous inside `[-h⁻¹, h⁻¹]^d`, EVERY high-dimensional complex-balanced
reaction network `N` satisfying Pillar #2's projected face criterion, EVERY positive initial
concentration `x₀`, EVERY multi-angle illumination `(k, θ)`, and EVERY continuous `L^∞(X)`
refractive-index coupling `Φ` (including `gladstoneDaleContrastLInfND`):
there exists a unique positive complex-balanced equilibrium `ceq` in the stoichiometric class of
`x₀` such that whenever `Φ ceq` lies inside `IsInBornRegimeND`, **every** positive mass-action
trajectory `x(t)` converges globally to `ceq` AND undergoes exact **all-time arbitrary-contrast
`d`-dim CGO + asymptotic optimal-linear Born–FUP tracking** (`DynamicHybridNDTracking`)! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem crnt_highDim_gac_to_hybridND_tomography {m : ℕ} (hd : 3 ≤ m + 1) (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X : Set (Rd (m + 1))) (hX : MeasurableSet X),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        ∀ {ι : Type*} [Fintype ι] (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j)),
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        ∃ (hnorm : ‖spatialProj X hX *
            spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ C * h ^ β)
          (hCh : C * h ^ β < 1),
        ∀ {S ρ_net : Type*} [Fintype S] [Fintype ρ_net] (N : ReactionNetwork S ρ_net)
          {k_rate : ρ_net → ℝ} (_ : ∀ r, 0 < k_rate r)
          {cstar : S → ℝ} (_ : ∀ s, 0 < cstar s) (_ : N.IsComplexBalanced k_rate cstar)
          (_ : ∀ W : Finset S, W.Nonempty →
            (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
            3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
            InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
          {x₀ : S → ℝ} (_ : ∀ s, 0 < x₀ s)
          (k : ι → ℝ) (θ : ι → Rd (m + 1)) {α_r L ρ_b k₀ : ℝ}
          (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
          (hRL : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) < L) (hρ0 : 0 < ρ_b) (hρ1 : ρ_b < 1)
          (_ : k₀ ≠ 0) (Φ : (S → ℝ) → LInfRd (m + 1) X),
          ∃! ceq : S → ℝ,
            (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
            N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
            (ContinuousAt Φ ceq →
              IsInBornRegimeND k (α_r := α_r) hX (Real.sqrt_pos.mpr (by positivity))
                (cube_subset_closedBall_sqrtD hXcube) (C * h ^ β) ρ_b (Φ ceq) →
              ∀ x : ℝ → S → ℝ, x 0 = x₀ →
                (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
                Tendsto x atTop (𝓝 ceq) ∧
                DynamicHybridNDTracking hd k θ hαr0 hαrd (Real.sqrt_pos.mpr (by positivity))
                  hRL hX Y hY (cube_subset_closedBall_sqrtD hXcube) ρ_b hnorm hCh k₀ Φ x ceq) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := m + 1) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X hX hh hXcube hXpor ι _ Y hY hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh⟩ := hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh
    hXcube hXpor hYcube hYpor
  have hCh_pos : 0 < C * h ^ β := mul_pos hC (Real.rpow_pos_of_pos hh.1 β)
  refine ⟨hnorm, hCh, ?_⟩
  intro S ρ_net _ _ N k_rate hk cstar hcstar hcb hface x₀ hx₀ k θ α_r L ρ_b k₀ hαr0 hαrd
    hRL hρ0 hρ1 hk₀ Φ
  obtain ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, hconv⟩, huniq⟩ :=
    globalAttractor_of_highDim_faceCriterion N hk hcstar hcb hface hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, fun hΦ hBornEq x hx0 hderiv => ?_⟩,
    fun y ⟨hy, hyClass, hyEq, hyCB, _⟩ => huniq y ⟨hy, hyClass, hyEq, hyCB, fun z hz0 hz =>
      tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hz
        (hz0 ▸ hx₀) hy (hz0 ▸ hyClass) hyEq⟩⟩
  have htx : Tendsto x atTop (𝓝 ceq) := hconv x hx0 hderiv
  exact ⟨htx, dynamicHybridNDTracking_of_tendsto hd k θ hαr0 hαrd
    (Real.sqrt_pos.mpr (by positivity)) hRL hX Y hY (cube_subset_closedBall_sqrtD hXcube)
    hnorm hCh_pos hCh hρ0 hρ1 hk₀ hΦ htx hBornEq⟩

/-- Specialization of `crnt_highDim_gac_to_hybridND_tomography` to 4D stoichiometric subspaces
(`finrank ℝ N.stoichiometricSubspace ≤ 4`), requiring the face criterion only on codimension-three
faces. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem crnt_finrank_le_four_to_hybridND_tomography {m : ℕ} {S ρ_net ι : Type*}
    [Fintype S] [Fintype ρ_net] [Fintype ι] (hd : 3 ≤ m + 1) (N : ReactionNetwork S ρ_net)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 4)
    {k_rate : ρ_net → ℝ} (hk : ∀ r, 0 < k_rate r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k_rate cstar)
    (hcodim3 : ∀ W : Finset S, W.Nonempty →
      Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) = 3 →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    (k : ι → ℝ) (θ : ι → Rd (m + 1)) {α_r R L : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ))
    (hR : 0 < R) (hRL : 2 * R < L) {X : Set (Rd (m + 1))} (hX : MeasurableSet X)
    (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) {α_fup ρ_b : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ_b) (hρ1 : ρ_b < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (Φ : (S → ℝ) → LInfRd (m + 1) X) :
    ∃! ceq : S → ℝ,
      (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
      (ContinuousAt Φ ceq →
        IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ_b (Φ ceq) →
        ∀ x : ℝ → S → ℝ, x 0 = x₀ →
          (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
          Tendsto x atTop (𝓝 ceq) ∧
          DynamicHybridNDTracking hd k θ hαr0 hαrd hR hRL hX Y hY hXsub ρ_b hnorm hα1 k₀
            Φ x ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, hconv⟩, huniq⟩ :=
    globalAttractor_of_finrank_le_four N hdim hk hcstar hcb hcodim3 hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, fun hΦ hBornEq x hx0 hderiv => ?_⟩,
    fun y ⟨hy, hyClass, hyEq, hyCB, _⟩ => huniq y ⟨hy, hyClass, hyEq, hyCB, fun z hz0 hz => by
      have hface : ∀ W : Finset S, W.Nonempty →
          (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
          3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
          InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W) := fun W hW hker hge3 => by
        have hlt := finrank_map_restrictTo_lt N.stoichiometricSubspace W hker
        exact hcodim3 W hW (by omega)
      exact tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hz
        (hz0 ▸ hx₀) hy (hz0 ▸ hyClass) hyEq⟩⟩
  have htx : Tendsto x atTop (𝓝 ceq) := hconv x hx0 hderiv
  exact ⟨htx, dynamicHybridNDTracking_of_tendsto hd k θ hαr0 hαrd hR hRL hX Y hY hXsub
    hnorm hα0 hα1 hρ0 hρ1 hk₀ hΦ htx hBornEq⟩

end LiveCRNTHybridND

/-! ### Section 2: Complete Multi-Modality & Minimax-Optimal Tomography Spine Bundle -/

section CompleteTomographySpine

/-- **Complete Multi-Modality & Minimax-Optimal Closed-Form Nonlinear Diffraction Tomography Spine
(`∀ d ≥ 2` & `∀ d ≥ 3`):**
Packages in a single verified theorem all four crowning theorems of Track A:
1. **Master Unification (`GlobalNonlinearDiffractionTomography`):** 2D quasiconformal + 3D hybrid
   Born–CGO / distributional PDE / Sommerfeld / `S² ↔ ∂Q_L` + `d ≥ 3` CGO / box DtN + 3-tier
   stability hierarchy `O(δ) ≪ O(δ^γ) ≪ O((log(1/δ))^{-γ})`;
2. **All-`d ≥ 3` Physical `S^{d-1} ↔ S^{d-1}_ℂ` + Herglotz + `2d`-Face `∂Q_L` DtN Duality
   (`ScatteringAmplitudeToCGOND`);**
3. **All-`d ≥ 3` Hybrid Born–CGO Two-Regime + Joint Uniqueness + Smooth Super-Ewald Separation
   (`BornCGOHybridTomographyND`);**
4. **All-`d ≥ 3` Alessandrini–Mandache Minimax Optimality of Logarithmic Stability
   (`MandacheLogStabilityOptimalityND`):** matching upper bound + impossibility of ANY Hölder rate
   + explicit logarithmic minimax lower bounds for exterior evanescent probes and physical `S^{d-1}`
   far-field data. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem complete_nonlinear_diffraction_tomography_spine_bundle
    (ν : ℝ) (hν : 0 < ν)
    -- 3D multi-angle parameters
    {ι3 : Type*} [Fintype ι3] (k3 : ι3 → ℝ) (θ3 : ι3 → R3) (hθ3 : ∀ j, ‖θ3 j‖ = 1)
    {X3 : Set R3} (hX3 : MeasurableSet X3) (Y3 : ι3 → Set R3) (hY3 : ∀ j, MeasurableSet (Y3 j))
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {α_f3 ρ3 : ℝ}
    (hnorm3 : ‖spatialProj X3 hX3 * spectralProj (jointMask Y3) (measurableSet_jointMask Y3 hY3)‖ ≤
      α_f3)
    (hα30 : 0 < α_f3) (hα31 : α_f3 < 1) (hρ30 : 0 < ρ3) (hρ31 : ρ3 < 1)
    {η_weak3 : SupportedL2 X3 hX3}
    (hη_weak3 : maxWavenumber k3 ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) * ‖η_weak3‖ <
      (ρ3 / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι3 : ℝ) * (1 - α_f3)⁻¹))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3)
    -- All-dimension d = m + 1 ≥ 3 hybrid, physical S^{d-1}, and Mandache parameters
    {m : ℕ} (hd : 3 ≤ m + 1) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {ιd : Type*} [Fintype ιd] (kd : ιd → ℝ) (θd : ιd → Rd (m + 1))
    {α_r Rd_rad : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ)) (hRd : 0 < Rd_rad)
    {Xd : Set (Rd (m + 1))} (hXd : MeasurableSet Xd) (Yd : ιd → Set (Rd (m + 1)))
    (hYd : ∀ j, MeasurableSet (Yd j)) (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
    {α_fd ρd : ℝ}
    (hnormd : ‖spatialProj Xd hXd * spectralProj (jointMask Yd) (measurableSet_jointMask Yd hYd)‖ ≤
      α_fd)
    (hαd0 : 0 < α_fd) (hαd1 : α_fd < 1) (hρd0 : 0 < ρd) (hρd1 : ρd < 1)
    {Ld : ℝ} (hRLd : 2 * Rd_rad < Ld)
    -- Shared wavenumber, contrast, Sobolev, and noise parameters
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) :
    -- (1) Master d ≥ 2 closed-form diffraction tomography + 3-tier rate hierarchy
    (let γ := stabilityExponent α_s (m + 1);
      (∀ p' : ℝ, 1 < p' → IsBound p' ((1547 / 1000 : ℝ) * (pstar p' - 1))) ∧
      (let S3 := multiAngleHelmholtz3DSystem k3 θ3 hX3 Y3 hY3 hR3 hX3sub;
        let K3 := multiAnglePapoulisGerchbergCLM hX3 Y3 hY3 (hnorm3.trans_lt hα31);
        S3.invBornSum K3 (S3.forwardMap η_weak3) = η_weak3) ∧
      0 < γ ∧ γ < 1 ∧
      Tendsto (fun δ : ℝ => δ / δ ^ γ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ : ℝ => δ ^ γ / (Real.log (1 / δ)) ^ (-γ)) (𝓝[>] 0) (𝓝 0)) ∧
    -- (2) All-d ≥ 3 Physical S^{d-1} ↔ S^{d-1}_ℂ + Herglotz + 2d-Face ∂Q_L DtN Duality
    (∀ (η : LInfRd (m + 1) Xd) (ξ : Rd (m + 1)) {s : ℝ} (hs : 0 < s),
      scatteringAmpComplexND k₀ η (cgoWavefieldL2ND hd hXd hRd hXdsub ξ k₀ η hs hRLd)
          (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k₀ s)) =
        cgoScatteringTransformND hd hXd hRd hXdsub k₀ η ξ s hRLd ∧
      (∀ {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u),
        (∀ x ∈ boxSetND (cgoFrameND hd ξ) Ld,
          laplacian u x + (k₀ : ℂ) ^ 2 * u x +
            (((k₀ ^ 2 : ℝ) : ℂ) * contrastExtND Xd η x) * u x = 0) →
        scatteringAmpComplexND k₀ η (contDiffToL2ND hXd hRd hXdsub hu)
            (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k₀ s)) =
          -boxBoundaryFluxND (cgoFrameND hd ξ) Ld
            (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k₀ s))) u)) ∧
    -- (3) All-d ≥ 3 Hybrid Born–CGO two-regime recovery & joint uniqueness
    (let Sd := multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) kd θd hαr0 hαrd hRd hXd Yd hYd hXdsub;
      let Kd := multiAnglePapoulisGerchbergCLMND hXd Yd hYd (hnormd.trans_lt hαd1);
      (∀ η : LInfRd (m + 1) Xd,
        (∀ ξ : Rd (m + 1), Tendsto (fun s : ℝ =>
            ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hXd hRd hXdsub k₀ η ξ s hRLd)
          atTop (𝓝 (𝓕 (contrastExtND Xd η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
        (IsInBornRegimeND kd (α_r := α_r) hXd hRd hXdsub α_fd ρd η →
          (Sd.invBornSum Kd (Sd.forwardMap (lInfToSupportedL2ND hXd hRd hXdsub η)) : L2R (m + 1)) =
            contrastExtL2ND hXd hRd hXdsub η)) ∧
      (∀ (k2 : Fin 2 → ℝ) (_θ2 : Fin 2 → Rd (m + 1)), k2 0 ≠ 0 →
        let Y2 := twoViewBlindMaskND (by omega : 1 ≤ m + 1) (maxWavenumber k2)
        let hY2 := measurableSet_twoViewBlindMaskND (by omega : 1 ≤ m + 1) (maxWavenumber k2)
        ∃ (r α_f : ℝ) (hr : 0 < r) (_ : 0 < α_f) (_ : α_f < 1),
          let X2 : Set (Rd (m + 1)) := Metric.closedBall (0 : Rd (m + 1)) r
          let hX2 : MeasurableSet X2 := isClosed_closedBall.measurableSet
          r ≤ 1 ∧
          ‖spatialProj X2 hX2 *
              spectralProj (jointMask Y2) (measurableSet_jointMask Y2 hY2)‖ ≤ α_f ∧
          ∃ (η_weak η_strong : LInfRd (m + 1) X2),
            η_weak ≠ 0 ∧
            IsInBornRegimeND k2 (α_r := α_r) hX2 hr Subset.rfl α_f (1 / 2) η_weak ∧
            max B (bornRegimeThresholdND (Fin 2) α_f (1 / 2)) <
              maxWavenumber k2 ^ 2 * rieszKernelConst (m + 1) α_r r *
                ‖lInfToSupportedL2ND hX2 hr Subset.rfl η_strong‖)) ∧
    -- (4) All-d ≥ 3 Alessandrini–Mandache minimax optimality of logarithmic stability
    ((∀ (ℛ : (Rd (m + 1) → Rd (m + 1) → ℂ) → L2R (m + 1)) {C γ : ℝ}, 0 ≤ C → 0 < γ →
        ¬ (∀ M' : ℝ, max (2 * |k₀| / Real.pi + 1) 1 ≤ M' →
          ∀ δ : ℝ, (∀ ω θ' : Rd (m + 1), ‖ω‖ = 1 → ‖θ'‖ = 1 →
              ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
                (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M')) ω θ'‖ ≤ δ) →
            max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
                ‖ℛ (bornFarFieldND k₀ 0) -
                  modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M'‖ ≤ C * δ ^ γ)) ∧
      (let g : ℝ := Ld / 2 - Rd_rad;
        let C₂ : ℝ := k₀ ^ 2 * (unitBallVol (m + 1) * Rd_rad ^ (m + 1));
        let c₁ : ℝ := 2 ^ (-(α_s / 2)) * Real.sqrt (unitBallVol (m + 1) * (Rd_rad / 2) ^ (m + 1));
        let M₀ : ℝ := max (2 * |k₀|) 1;
        ∀ {δ : ℝ}, 0 < δ → δ ≤ C₂ * Real.exp (-g * M₀) →
          let M_δ : ℝ := (1 / g) * Real.log (C₂ / δ);
          ‖evanescentBoundaryProbeND (by omega : 2 ≤ m + 1) b k₀ M_δ Ld
            (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M_δ)‖ ≤ δ ∧
          ∀ ℛ : ℂ → L2R (m + 1),
            (c₁ * g ^ α_s / 2) * (Real.log (C₂ / δ)) ^ (-α_s) ≤
              max ‖ℛ 0 - 0‖
                ‖ℛ 0 - modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M_δ‖) ∧
      (let M₀ : ℝ := max (2 * |k₀| / Real.pi + 1) 1;
        let c₁ : ℝ := 2 ^ (-((m + 1 : ℕ) : ℝ) / 4 - α_s / 2);
        ∀ {δ : ℝ}, 0 < δ → δ ≤ k₀ ^ 2 * Real.exp (-(Real.pi / 4) * M₀ ^ 2) →
          let M_δ : ℝ := Real.sqrt ((4 / Real.pi) * Real.log (k₀ ^ 2 / δ));
          (∀ ω θ' : Rd (m + 1), ‖ω‖ = 1 → ‖θ'‖ = 1 →
            ‖bornFarFieldND k₀ (modulatedGaussianFunND (by omega : 1 ≤ m + 1) α_s M_δ) ω θ'‖ ≤ δ) ∧
          ∀ ℛ : (Rd (m + 1) → Rd (m + 1) → ℂ) → L2R (m + 1),
            (c₁ * (Real.pi / 4) ^ (α_s / 2) / 2) * (Real.log (k₀ ^ 2 / δ)) ^ (-(α_s / 2)) ≤
              max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
                ‖ℛ (bornFarFieldND k₀ 0) -
                  modulatedGaussianL2ND (by omega : 1 ≤ m + 1) α_s M_δ‖)) := by
  have hmaster := closedForm_nonlinear_diffraction_tomography_master_theorem ν hν k3 θ3 hθ3 hX3 Y3
    hY3 hR3 hX3sub hnorm3 hα30 hα31 hρ30 hρ31 hη_weak3 hRL3 hd hXd hRd hXdsub hRLd hk₀ hM hB hαs hc
  have hhyb := global_hybrid_closedForm_ND_tomography_capstone hd kd θd hαr0 hαrd hRd hXd Yd hYd
    hXdsub hnormd hαd0 hαd1 hρd0 hρd1 hk₀ hRLd hc hαs hB
  have hmand := alessandrini_mandache_minimax_optimality_capstone_ND hd b hk₀ hRd hRLd hM hαs hc
  refine ⟨⟨hmaster.1.2.1, hmaster.2.1.2.1, hmaster.2.2.2.1, hmaster.2.2.2.2.1,
      hmaster.2.2.2.2.2.1, hmaster.2.2.2.2.2.2⟩,
    fun η ξ {s} hs => ?_,
    ⟨hhyb.1, hhyb.2.2.1⟩,
    ⟨hmand.2.1, hmand.2.2.1, hmand.2.2.2⟩⟩
  have hphys := physical_farField_to_cgo_inversion_capstone_ND hd hXd hRd hXdsub hk₀ hRLd η ξ hs
  exact ⟨hphys.2.1, hphys.2.2.2.2⟩

end CompleteTomographySpine

/-! ### Section 3: Ultimate ATLAS Six-Pillars × Nonlinear Diffraction Tomography Capstone -/

section UltimateGrandCapstone

/-- **ULTIMATE GRAND CAPSTONE — ALL SIX ATLAS PILLARS × BRIDGE 2 × GLOBAL CLOSED-FORM NONLINEAR
DIFFRACTION TOMOGRAPHY (`∀ d ≥ 2`, `∀ d ≥ 3`, ALL CONTRAST REGIMES, ALL MODALITIES, MINIMAX
OPTIMAL):**

Single machine-verified theorem (zero `sorry`, standard axioms `[propext, Classical.choice,
Quot.sound]` only) simultaneously certifying:
1. **All Six ATLAS Pillars (`AllPillarTomographyConvergence`):**
   - Pillar #1: Cross-dimension statistical mechanics (`d = 2, 3, 4` Ising & percolation);
   - Pillar #2: High-dimensional (`d_S ≥ 4`) multi-linkage CRNT Global Attractor Conjecture;
   - Pillar #3: 2D Planar Anderson random Hamiltonian + full `B(ℓ²(ℕ))` Kadison–Singer pure-state
     unique extension + Berger–Coburn Fock-space refutation;
   - Pillar #4: Sharp two-sided 4D sphere packing bracket `π²/16 ≤ Δ₄ ≤ (π²/2) · 0.13029`;
   - Pillar #5: Sharp Beurling–Ahlfors `‖B‖_p ≤ 1.547 (p* - 1)` beating Bañuelos–Janakiraman;
   - Pillar #6A: Unconditional Avila–Jitomirskaya Ten Martini Cantor spectrum;
   - Pillar #6B: Constructive non-vacuous positive-volume 3D super-Ewald Helmholtz recovery.
2. **Bridge 2 (`SpectralQuasiconformalBridge`):**
   - Full-measure critical Ten Martini gap resolvent Kadison–Singer paving & Combes–Thomas decay,
     2D Beurling–Ahlfors Cohen FUP supercritical Beltrami contraction, Fock heat–Beurling
     commutation & `L^∞` separation, and almost-sure 2D planar Anderson checkerboard 2-paving &
     off-spectrum resolvent paving.
3. **All-Dimension (`d ≥ 3`) Live CRNT-Coupled Two-Regime Hybrid Tomography:**
   - High-dimensional CRNT mass-action trajectories tracked at ALL times by arbitrary-contrast
     `S^{d-1}_ℂ` CGO scattering and transitioning asymptotically into optimal-linear `O(δ)`
     multi-angle FUP Born recovery.
4. **Full Track A Closed-Form Nonlinear Diffraction Tomography Spine & Minimax Optimality:**
   - Complete `d ≥ 2` Master Unification + 3-tier `O(δ) ≪ O(δ^γ) ≪ O((log(1/δ))^{-γ})` rate
     hierarchy + all-`d ≥ 3` physical `S^{d-1} ↔ S^{d-1}_ℂ` & `2d`-face `∂Q_L` DtN duality +
     all-`d ≥ 3` hybrid Born–CGO & smooth super-Ewald separation + all-`d ≥ 3` Alessandrini–
     Mandache minimax optimality of logarithmic stability. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem atlas_six_pillars_closedForm_nonlinear_diffraction_tomography_grand_capstone
    -- Bridge 2 spectral / quasiconformal / disorder parameters
    {α_amo coupling : ℝ} (hα_amo : Irrational α_amo) (hc_amo : |coupling| = 1) (θ_amo : ℝ)
    {ε h_dis : ℝ} (hε : 0 < ε) (hh_dis : 0 < h_dis)
    (ν : ℝ) (hν : 0 < ν) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    -- 3D multi-angle parameters
    {ι3 : Type*} [Fintype ι3] (k3 : ι3 → ℝ) (θ3 : ι3 → R3) (hθ3 : ∀ j, ‖θ3 j‖ = 1)
    {X3 : Set R3} (hX3 : MeasurableSet X3) (Y3 : ι3 → Set R3) (hY3 : ∀ j, MeasurableSet (Y3 j))
    {R3_rad : ℝ} (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {α_f3 ρ3 : ℝ}
    (hnorm3 : ‖spatialProj X3 hX3 * spectralProj (jointMask Y3) (measurableSet_jointMask Y3 hY3)‖ ≤
      α_f3)
    (hα30 : 0 < α_f3) (hα31 : α_f3 < 1) (hρ30 : 0 < ρ3) (hρ31 : ρ3 < 1)
    {η_weak3 : SupportedL2 X3 hX3}
    (hη_weak3 : maxWavenumber k3 ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) * ‖η_weak3‖ <
      (ρ3 / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι3 : ℝ) * (1 - α_f3)⁻¹))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3)
    -- All-dimension d = m + 1 ≥ 3 parameters
    {m : ℕ} (hd : 3 ≤ m + 1) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {ιd : Type*} [Fintype ιd] (kd : ιd → ℝ) (θd : ιd → Rd (m + 1))
    {α_r Rd_rad : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < ((m + 1 : ℕ) : ℝ)) (hRd : 0 < Rd_rad)
    {Xd : Set (Rd (m + 1))} (hXd : MeasurableSet Xd) (Yd : ιd → Set (Rd (m + 1)))
    (hYd : ∀ j, MeasurableSet (Yd j)) (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
    {α_fd ρd : ℝ}
    (hnormd : ‖spatialProj Xd hXd * spectralProj (jointMask Yd) (measurableSet_jointMask Yd hYd)‖ ≤
      α_fd)
    (hαd0 : 0 < α_fd) (hαd1 : α_fd < 1) (hρd0 : 0 < ρd) (hρd1 : ρd < 1)
    {Ld : ℝ} (hRLd : 2 * Rd_rad < Ld)
    -- Shared wavenumber, contrast, Sobolev, and noise parameters
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hαs : 0 < α_s)
    (hc : 0 < c) :
    -- (I) All Six ATLAS Pillars (StatMech, Anderson/KS/BC, 4D Packing, BA 1.547, Ten Martini, 3D)
    ((StatMech.Ising.magnetization 3 (StatMech.Ising.betaC 3) = 0 ∧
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
    -- (II) Bridge 2: Critical Ten Martini paving, Fock heat–Beurling commutation, Anderson 2-paving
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
    -- (III) All-Dimension (d ≥ 3) Live CRNT-Coupled Two-Regime Hybrid Born–CGO Tracking
    (∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X : Set (Rd (m + 1))) (hX : MeasurableSet X),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        ∀ {ι : Type*} [Fintype ι] (Y : ι → Set (Rd (m + 1))) (hY : ∀ j, MeasurableSet (Y j)),
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        ∃ (hnorm : ‖spatialProj X hX *
            spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ C * h ^ β)
          (hCh : C * h ^ β < 1),
        ∀ {S ρ_net : Type*} [Fintype S] [Fintype ρ_net] (N : ReactionNetwork S ρ_net)
          {k_rate : ρ_net → ℝ} (_ : ∀ r, 0 < k_rate r)
          {cstar : S → ℝ} (_ : ∀ s, 0 < cstar s) (_ : N.IsComplexBalanced k_rate cstar)
          (_ : ∀ W : Finset S, W.Nonempty →
            (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
            3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
            InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
          {x₀ : S → ℝ} (_ : ∀ s, 0 < x₀ s)
          (k : ι → ℝ) (θ : ι → Rd (m + 1)) {α_r' L' ρ_b' k₀' : ℝ}
          (hαr0' : 0 < α_r') (hαrd' : 2 * α_r' < ((m + 1 : ℕ) : ℝ))
          (hRL' : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) < L') (hρ0' : 0 < ρ_b') (hρ1' : ρ_b' < 1)
          (_ : k₀' ≠ 0) (Φ : (S → ℝ) → LInfRd (m + 1) X),
          ∃! ceq : S → ℝ,
            (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
            N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
            (ContinuousAt Φ ceq →
              IsInBornRegimeND k (α_r := α_r') hX (Real.sqrt_pos.mpr (by positivity))
                (cube_subset_closedBall_sqrtD hXcube) (C * h ^ β) ρ_b' (Φ ceq) →
              ∀ x : ℝ → S → ℝ, x 0 = x₀ →
                (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
                Tendsto x atTop (𝓝 ceq) ∧
                DynamicHybridNDTracking hd k θ hαr0' hαrd' (Real.sqrt_pos.mpr (by positivity))
                  hRL' hX Y hY (cube_subset_closedBall_sqrtD hXcube) ρ_b' hnorm hCh k₀'
                  Φ x ceq)) ∧
    -- (IV) Complete d ≥ 2 & d ≥ 3 Nonlinear Diffraction Tomography Spine + Minimax Optimality
    ((let γ := stabilityExponent α_s (m + 1);
        0 < γ ∧ γ < 1 ∧
        Tendsto (fun δ : ℝ => δ / δ ^ γ) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun δ : ℝ => δ ^ γ / (Real.log (1 / δ)) ^ (-γ)) (𝓝[>] 0) (𝓝 0)) ∧
      (let Sd := multiAngleRieszNDSystem (by omega : 1 ≤ m + 1) kd θd hαr0 hαrd hRd hXd Yd hYd
          hXdsub;
        let Kd := multiAnglePapoulisGerchbergCLMND hXd Yd hYd (hnormd.trans_lt hαd1);
        ∀ (η : LInfRd (m + 1) Xd),
          (∀ (ξ : Rd (m + 1)) {s : ℝ} (hs : 0 < s),
            scatteringAmpComplexND k₀ η (cgoWavefieldL2ND hd hXd hRd hXdsub ξ k₀ η hs hRLd)
                (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k₀ s)) =
              cgoScatteringTransformND hd hXd hRd hXdsub k₀ η ξ s hRLd ∧
            Tendsto (fun s' : ℝ =>
                ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ *
                  cgoScatteringTransformND hd hXd hRd hXdsub k₀ η ξ s' hRLd)
              atTop (𝓝 (𝓕 (contrastExtND Xd η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
          (IsInBornRegimeND kd (α_r := α_r) hXd hRd hXdsub α_fd ρd η →
            (Sd.invBornSum Kd (Sd.forwardMap (lInfToSupportedL2ND hXd hRd hXdsub η)) :
              L2R (m + 1)) = contrastExtL2ND hXd hRd hXdsub η)) ∧
      (∀ (ℛ : (Rd (m + 1) → Rd (m + 1) → ℂ) → L2R (m + 1)) {C γ : ℝ}, 0 ≤ C → 0 < γ →
        ¬ (∀ M' : ℝ, max (2 * |k₀| / Real.pi + 1) 1 ≤ M' →
          ∀ δ : ℝ, (∀ ω θ' : Rd (m + 1), ‖ω‖ = 1 → ‖θ'‖ = 1 →
              ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd (m + 1)) Rd_rad)
                (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M')) ω θ'‖ ≤ δ) →
            max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
                ‖ℛ (bornFarFieldND k₀ 0) -
                  modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M'‖ ≤ C * δ ^ γ)) ∧
      (let g : ℝ := Ld / 2 - Rd_rad;
        let C₂ : ℝ := k₀ ^ 2 * (unitBallVol (m + 1) * Rd_rad ^ (m + 1));
        let c₁ : ℝ := 2 ^ (-(α_s / 2)) * Real.sqrt (unitBallVol (m + 1) * (Rd_rad / 2) ^ (m + 1));
        let M₀ : ℝ := max (2 * |k₀|) 1;
        ∀ {δ : ℝ}, 0 < δ → δ ≤ C₂ * Real.exp (-g * M₀) →
          let M_δ : ℝ := (1 / g) * Real.log (C₂ / δ);
          ‖evanescentBoundaryProbeND (by omega : 2 ≤ m + 1) b k₀ M_δ Ld
            (modulatedBumpLInfND (by omega : 1 ≤ m + 1) hRd α_s M_δ)‖ ≤ δ ∧
          ∀ ℛ : ℂ → L2R (m + 1),
            (c₁ * g ^ α_s / 2) * (Real.log (C₂ / δ)) ^ (-α_s) ≤
              max ‖ℛ 0 - 0‖
                ‖ℛ 0 - modulatedBumpL2ND (by omega : 1 ≤ m + 1) hRd α_s M_δ‖)) := by
  have h6 := all_six_pillars_diffraction_tomography_convergence
  have hb2 := bridge2_spectral_quasiconformal_fock_capstone hα_amo hc_amo θ_amo hε hh_dis ν hν M
    hM hp
  have hcrnt := crnt_highDim_gac_to_hybridND_tomography hd ν hν
  have hspine := complete_nonlinear_diffraction_tomography_spine_bundle ν hν k3 θ3 hθ3 hX3 Y3 hY3
    hR3 hX3sub hnorm3 hα30 hα31 hρ30 hρ31 hη_weak3 hRL3 hd b kd θd hαr0 hαrd hRd hXd Yd hYd
    hXdsub hnormd hαd0 hαd1 hρd0 hρd1 hRLd hk₀ hM hB hαs hc
  refine ⟨⟨⟨h6.1.1, h6.1.2.1, h6.1.2.2.1⟩, h6.2.2.1.2.1, ⟨h6.2.2.2.1.1, h6.2.2.2.1.2.1⟩,
      fun p' hp' _ => (h6.2.2.2.2.1 p' hp').1, h6.2.2.2.2.2.1, h6.2.2.2.2.2.2⟩,
    ⟨⟨hb2.1.1, hb2.1.2.1⟩, hb2.2.2.2.1.2.1, ?_⟩,
    hcrnt,
    ⟨⟨hspine.1.2.2.1, hspine.1.2.2.2.1, hspine.1.2.2.2.2.1, hspine.1.2.2.2.2.2⟩,
      fun η => ⟨fun ξ {s} hs => ⟨(hspine.2.1 η ξ hs).1, (hspine.2.2.1.1 η).1 ξ⟩,
        (hspine.2.2.1.1 η).2⟩,
      hspine.2.2.2.1, hspine.2.2.2.2.1⟩⟩
  obtain ⟨rA, hrA, hA⟩ := hb2.2.2.2.2
  refine ⟨rA, hrA, ?_⟩
  filter_upwards [hA] with v hv
  obtain ⟨H, hHsa, hHeq, hHnorm, hChk, -, -⟩ := hv
  exact ⟨H, hHsa, hHeq, hHnorm, hChk⟩

end UltimateGrandCapstone

end Domains.Physics.NonlinearDiffractionTomographyGrandCapstone
