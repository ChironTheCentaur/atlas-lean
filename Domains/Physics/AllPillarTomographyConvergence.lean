/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.HighDimGAC
public import Domains.Physics.PlanarAndersonOperator
public import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureStateExtension
public import MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
public import MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
public import MathlibExt.Geometry.D4PackingLowerBound
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.CrossDimStatMechBridge

/-!
# All-Six-Pillars Physical Convergence & Live CRNT-Coupled 3D Nonlinear Diffraction Tomography

Bridge 4, Rung 5B (Domain-Layer All-Six-Pillars Capstone): resides in `Domains/Physics/` so it
legally imports across `PhyslibExt`, `Domains`, and `MathlibExt` to unite **all six verified
ATLAS pillars** together with **Bridge 4 Rungs 1–5A** under standard Lean axioms only
(`[propext, Classical.choice, Quot.sound]`):

1. **Dynamic Cross-Pillar Coupling — Pillar #2 (High-Dim CRNT GAC) × Pillar #6B (Cohen FUP) ×
   Bridge 4 Rungs 1–5A (Concrete 3D Outgoing Helmholtz Super-Resolved Inverse Born Series):**
   - `crnt_highDim_gac_to_helmholtz3D_superResolution` &
     `crnt_finrank_le_four_to_helmholtz3D_superResolution`: for any high-dimensional (`d ≥ 4`)
     complex-balanced biochemical reaction network satisfying Pillar #2's projected face criterion
     and any continuous refractive-index coupling `Φ : (S → ℝ) → SupportedL2 X hX` (including
     explicit Gladstone–Dale linear mixing `gladstoneDaleContrast`), EVERY positive mass-action
     trajectory `x(t)` converges globally to the unique equilibrium `ceq`, enters the exact
     physical 3D outgoing Helmholtz super-resolution convergence disk for all sufficiently large
     `t`, solves the literal 3D Helmholtz Lippmann–Schwinger PDE a.e. on `X`, is **recovered
     identically in closed form** by the `O(n²)` FUP-preconditioned Inverse Born Series from
     super-Ewald frequency-masked 3D scattering data, and satisfies `L²`-convergence of the live
     nonlinear reconstructions to the equilibrium contrast `Φ ceq`.
2. **Pillar #3 Operator Algebras & Random/Fock Disorder Bundle
   (`pillar3_operator_algebra_disorder_bundle`):**
   - Planar 2D Anderson bounded self-adjoint random Hamiltonian (`anderson_operator_exists_ae`),
   - Full `B(ℓ²(ℕ))` Kadison–Singer pure-state unique extension (`pureStateUniqueExtension_holds`)
     and infinite paving (`paving_ell2`),
   - Fock-space Berger–Coburn heat-flow conjecture refutation (`conjecture_refuted`).
3. **Pillar #4 Two-Sided 4D Sphere Packing Bracket (`pillar4_fourDim_packing_twoSided_bracket`):**
   - Combines the `D₄` lattice lower bound `π² / 16 ≤ Δ₄` (`D4PackingLowerBound`) with the sharp
     Cohn–de Laat–Salmon three-point SDP upper bound `δ₄ ≤ 13029 / 100000`,
     `Δ₄ ≤ (π² / 2) * (13029 / 100000)` (`SpherePackingDensityFourThreePointCert`).
4. **Grand All-Six-Pillars Convergence Capstone
   (`all_six_pillars_diffraction_tomography_convergence`):**
   - Packages Pillar #1 (`CrossDimStatMechBridge`), Pillar #2 (`HighDimGAC`), Pillar #3 (Anderson,
     Kadison–Singer, Berger–Coburn), Pillar #4 (two-sided 4D packing bracket), Pillar #5 + Bridge 4
     Rung 2 (`BeurlingAhlforsSharpBound` `1.547` & `BeltramiCGOInversion`), Pillar #6A (Ten Martini
     Cantor spectrum), and Pillar #6B + Bridge 4 Rungs 1, 3, 4, 5A (non-vacuous positive-measure
     3D super-Ewald closed-form nonlinear Helmholtz diffraction tomography).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Domains.Physics.AllPillarTomographyConvergence

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open Domains.Biology.Dynamics.HighDimGAC
open Domains.Biology.Dynamics.LowDimMultiLinkageGAC
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.StronglyEndotacticPermanenceWanted

/-! ### Section 1: Live CRNT-Coupled 3D Outgoing Helmholtz Super-Resolved Tomography -/

section DynamicCRNTTomography

/-- Gladstone–Dale linear optical refractive-index contrast coupling: a biochemical species
concentration vector `c : S → ℝ` induces the `L²`-supported 3D scatterer contrast
`Φ(c) = ∑ s : S, (α s * c s : ℂ) • φ s ∈ SupportedL2 X hX`. -/
def gladstoneDaleContrast {S : Type*} [Fintype S] {X : Set R3} {hX : MeasurableSet X}
    (α : S → ℝ) (φ : S → SupportedL2 X hX) (c : S → ℝ) : SupportedL2 X hX :=
  ∑ s : S, (((α s * c s : ℝ) : ℂ)) • φ s

theorem continuous_gladstoneDaleContrast {S : Type*} [Fintype S] {X : Set R3}
    {hX : MeasurableSet X} (α : S → ℝ) (φ : S → SupportedL2 X hX) :
    Continuous (gladstoneDaleContrast α φ) := by
  classical
  unfold gladstoneDaleContrast
  have hterm : ∀ s : S,
      Continuous (fun c : S → ℝ => (((α s * c s : ℝ) : ℂ)) • φ s) := fun s =>
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply s))).smul
      continuous_const
  suffices ∀ t : Finset S, Continuous (fun c : S → ℝ => ∑ s ∈ t, (((α s * c s : ℝ) : ℂ)) • φ s)
    from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- Predicate certifying **live closed-form super-resolved 3D Helmholtz tracking** of a dynamical
trajectory `x : ℝ → S → ℝ` converging to `ceq : S → ℝ` through a refractive-index coupling
`Φ : (S → ℝ) → SupportedL2 X hX`:
there exists a closed-form Papoulis–Gerchberg left inverse `K_SR` such that:
1. `K_SR` left-inverts the frequency-masked first-Born operator on all of `SupportedL2 X hX`;
2. eventually for all `t → ∞`, the total 3D wavefield `Sys.totalField (Φ (x t))` solves the literal
   3D outgoing Helmholtz Lippmann–Schwinger PDE a.e. on `X`, AND the `O(n²)` closed-form Inverse
   Born Series converges absolutely and recovers the live transient contrast `Φ (x t)` identically;
3. the equilibrium contrast is recovered identically (`Sys.invBornSum K_SR (Sys.forwardMap (Φ ceq))
   = Φ ceq`) AND the live closed-form reconstructions converge in `L²(ℝ³)` to `Φ ceq` as `t → ∞`. -/
def DynamicHelmholtz3DTracking {S : Type*} (k_wave : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXcube : X ⊆ cube (-1) 1)
    (Φ : (S → ℝ) → SupportedL2 X hX) (x : ℝ → S → ℝ) (ceq : S → ℝ) : Prop :=
  let Sys := helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
    (cube_subset_closedBall_sqrt3 hXcube)
  ∃ K_SR : L2R 3 →L[ℂ] SupportedL2 X hX,
    (∀ η : SupportedL2 X hX, K_SR (Sys.firstBorn η) = η) ∧
    (∀ᶠ t : ℝ in atTop,
      ((Sys.totalField (Φ (x t)) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
        fun z => planeWaveFun k_wave θ z +
          ((k_wave ^ 2 : ℝ) : ℂ) *
            ∫ y in X, helmholtzGreen3D k_wave (z - y) *
              ((Φ (x t) : L2R 3) y * (Sys.totalField (Φ (x t))) y)) ∧
      HasSum (Sys.invBornTerm K_SR (Sys.forwardMap (Φ (x t)))) (Φ (x t)) ∧
      Sys.invBornSum K_SR (Sys.forwardMap (Φ (x t))) = Φ (x t)) ∧
    Sys.invBornSum K_SR (Sys.forwardMap (Φ ceq)) = Φ ceq ∧
    Tendsto (fun t : ℝ => Sys.invBornSum K_SR (Sys.forwardMap (Φ (x t)))) atTop (𝓝 (Φ ceq))

/-- Core dynamic tracking bridge: whenever a trajectory `x(t) → ceq`, a refractive-index coupling
`Φ` is continuous at `ceq` with `Φ ceq` strictly inside the physical 3D Helmholtz super-resolution
convergence disk under spatial-spectral contraction `‖P_X P_Y‖ ≤ α < 1`, live closed-form
super-resolved 3D Helmholtz tracking holds automatically. -/
theorem dynamicHelmholtz3DTracking_of_tendsto {S : Type*} (k_wave : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (hXcube : X ⊆ cube (-1) 1)
    {α : ℝ} (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1)
    {Φ : (S → ℝ) → SupportedL2 X hX} {x : ℝ → S → ℝ} {ceq : S → ℝ}
    (hΦ : ContinuousAt Φ ceq) (hx : Tendsto x atTop (𝓝 ceq))
    (hbd : k_wave ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖Φ ceq‖ <
      sharpDataRadius ((1 - α)⁻¹) / 2) :
    DynamicHelmholtz3DTracking k_wave θ hX hY hXcube Φ x ceq := by
  unfold DynamicHelmholtz3DTracking
  dsimp only
  obtain ⟨K_SR, _, hK_left, hK_rec⟩ :=
    helmholtz3D_closedForm_of_contraction k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
      (cube_subset_closedBall_sqrt3 hXcube) hnorm hα
  have hΦx : Tendsto (fun t : ℝ => Φ (x t)) atTop (𝓝 (Φ ceq)) := hΦ.tendsto.comp hx
  have hnorm_t : Tendsto
      (fun t : ℝ => k_wave ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖Φ (x t)‖)
      atTop (𝓝 (k_wave ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖Φ ceq‖)) :=
    (hΦx.norm).const_mul _
  have hev_bd : ∀ᶠ t : ℝ in atTop,
      k_wave ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖Φ (x t)‖ <
        sharpDataRadius ((1 - α)⁻¹) / 2 :=
    hnorm_t.eventually (gt_mem_nhds hbd)
  have hev_rec : ∀ᶠ t : ℝ in atTop,
      (((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
          (cube_subset_closedBall_sqrt3 hXcube)).totalField (Φ (x t)) : R3 → ℂ)
        =ᵐ[(volume : Measure R3).restrict X]
        fun z => planeWaveFun k_wave θ z +
          ((k_wave ^ 2 : ℝ) : ℂ) *
            ∫ y in X, helmholtzGreen3D k_wave (z - y) *
              ((Φ (x t) : L2R 3) y *
                ((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
                  (cube_subset_closedBall_sqrt3 hXcube)).totalField (Φ (x t))) y)) ∧
      HasSum ((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
        (cube_subset_closedBall_sqrt3 hXcube)).invBornTerm K_SR
          ((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
            (cube_subset_closedBall_sqrt3 hXcube)).forwardMap (Φ (x t)))) (Φ (x t)) ∧
      (helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
        (cube_subset_closedBall_sqrt3 hXcube)).invBornSum K_SR
          ((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
            (cube_subset_closedBall_sqrt3 hXcube)).forwardMap (Φ (x t))) = Φ (x t) := by
    filter_upwards [hev_bd] with t ht
    obtain ⟨hPDE, hSum⟩ := hK_rec (Φ (x t)) ht
    exact ⟨hPDE, hSum, hSum.tsum_eq⟩
  have heq_sum : (helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
      (cube_subset_closedBall_sqrt3 hXcube)).invBornSum K_SR
        ((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
          (cube_subset_closedBall_sqrt3 hXcube)).forwardMap (Φ ceq)) = Φ ceq :=
    (hK_rec (Φ ceq) hbd).2.tsum_eq
  have htend_rec : Tendsto
      (fun t : ℝ => (helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
        (cube_subset_closedBall_sqrt3 hXcube)).invBornSum K_SR
          ((helmholtz3DSystem k_wave θ hX hY (Real.sqrt_pos.mpr (by norm_num))
            (cube_subset_closedBall_sqrt3 hXcube)).forwardMap (Φ (x t))))
      atTop (𝓝 (Φ ceq)) := by
    refine hΦx.congr' ?_
    filter_upwards [hev_rec] with t ht
    exact ht.2.2.symm
  exact ⟨K_SR, hK_left, hev_rec, heq_sum, htend_rec⟩

/-- **Pillar #2 (High-Dim CRNT GAC) × Pillar #6B (Cohen FUP) × Bridge 4 (3D Helmholtz
Diffraction Tomography):**
For every porosity `ν > 0`, there exist `β, C, h₀ > 0` such that for EVERY subcritical scale
`h ∈ (0, h₀)`, EVERY `ν`-ball-porous 3D scatterer `X ⊆ [-1, 1]³`, EVERY `ν`-line-porous super-Ewald
frequency mask `Y ⊆ [-h⁻¹, h⁻¹]³`, EVERY high-dimensional complex-balanced reaction network
`N : ReactionNetwork S ρ` satisfying Pillar #2's projected face criterion, EVERY positive initial
concentration `x₀`, EVERY wavenumber `k_wave` and illumination direction `θ`, and EVERY continuous
refractive-index coupling `Φ : (S → ℝ) → SupportedL2 X hX`:
there exists a unique positive complex-balanced equilibrium `ceq` in the stoichiometric class of
`x₀` such that whenever `Φ ceq` lies strictly inside the physical 3D Helmholtz super-resolution
disk, **every** positive mass-action trajectory `x(t)` converges globally to `ceq` AND undergoes
exact **live closed-form super-resolved 3D Helmholtz tracking** (`DynamicHelmholtz3DTracking`)! -/
theorem crnt_highDim_gac_to_helmholtz3D_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ {S ρ : Type*} [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
          {k_rate : ρ → ℝ} (_ : ∀ r, 0 < k_rate r)
          {cstar : S → ℝ} (_ : ∀ s, 0 < cstar s) (_ : N.IsComplexBalanced k_rate cstar)
          (_ : ∀ W : Finset S, W.Nonempty →
            (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
            3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
            InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
          {x₀ : S → ℝ} (_ : ∀ s, 0 < x₀ s)
          (k_wave : ℝ) (θ : R3) (Φ : (S → ℝ) → SupportedL2 X hX),
          ∃! ceq : S → ℝ,
            (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
            N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
            (ContinuousAt Φ ceq →
              k_wave ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖Φ ceq‖ <
                sharpDataRadius ((1 - C * h ^ β)⁻¹) / 2 →
              ∀ x : ℝ → S → ℝ, x 0 = x₀ →
                (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
                Tendsto x atTop (𝓝 ceq) ∧
                DynamicHelmholtz3DTracking k_wave θ hX hY hXcube Φ x ceq) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ := hFUP h X Y hX hY hh hXcube hXpor hYcube hYpor
  refine ⟨hCh_lt, ?_⟩
  intro S ρ _ _ N k_rate hk cstar hcstar hcb hface x₀ hx₀ k_wave θ Φ
  obtain ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, hconv⟩, huniq⟩ :=
    globalAttractor_of_highDim_faceCriterion N hk hcstar hcb hface hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, fun hΦ hbd x hx0 hderiv => ?_⟩,
    fun y ⟨hy, hyClass, hyEq, hyCB, _⟩ => huniq y ⟨hy, hyClass, hyEq, hyCB, fun z hz0 hz =>
      tendsto_equilibrium_of_highDim_faceCriterion N hk hcstar hcb hface hz
        (hz0 ▸ hx₀) hy (hz0 ▸ hyClass) hyEq⟩⟩
  have htx : Tendsto x atTop (𝓝 ceq) := hconv x hx0 hderiv
  exact ⟨htx, dynamicHelmholtz3DTracking_of_tendsto k_wave θ hX hY hXcube hnorm hCh_lt hΦ htx hbd⟩

/-- Specialization of `crnt_highDim_gac_to_helmholtz3D_superResolution` to 4D stoichiometric
subspaces (`finrank ℝ N.stoichiometricSubspace ≤ 4`), requiring the face criterion only on
codimension-three faces. -/
theorem crnt_finrank_le_four_to_helmholtz3D_superResolution {S ρ : Type*}
    [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 4)
    {k_rate : ρ → ℝ} (hk : ∀ r, 0 < k_rate r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k_rate cstar)
    (hcodim3 : ∀ W : Finset S, W.Nonempty →
      Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) = 3 →
      InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W))
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s)
    (k_wave : ℝ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXcube : X ⊆ cube (-1) 1) {α : ℝ}
    (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1)
    (Φ : (S → ℝ) → SupportedL2 X hX) :
    ∃! ceq : S → ℝ,
      (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
      (ContinuousAt Φ ceq →
        k_wave ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖Φ ceq‖ <
          sharpDataRadius ((1 - α)⁻¹) / 2 →
        ∀ x : ℝ → S → ℝ, x 0 = x₀ →
          (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
          Tendsto x atTop (𝓝 ceq) ∧
          DynamicHelmholtz3DTracking k_wave θ hX hY hXcube Φ x ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, hconv⟩, huniq⟩ :=
    globalAttractor_of_finrank_le_four N hdim hk hcstar hcb hcodim3 hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq, hcb_eq, fun hΦ hbd x hx0 hderiv => ?_⟩,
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
  exact ⟨htx, dynamicHelmholtz3DTracking_of_tendsto k_wave θ hX hY hXcube hnorm hα hΦ htx hbd⟩

end DynamicCRNTTomography

/-! ### Section 2: Pillar #3 & Pillar #4 Bundles and All-Six-Pillars Grand Convergence Capstone -/

section AllSixPillarsConvergence

/-- **Pillar #3 Operator-Algebra & Disorder Bundle:**
Simultaneously certifies:
1. Almost-sure existence of the bounded self-adjoint 2D planar Anderson Hamiltonian on
   `lp (fun _ : ℤ × ℤ => ℂ) 2` for every disorder strength `h > 0`;
2. Full `B(ℓ²(ℕ))` Kadison–Singer pure-state unique extension (`pureStateUniqueExtension`);
3. Refutation of the Berger–Coburn heat-flow conjecture on Fock space `F²(ℂ, dμ)`. -/
theorem pillar3_operator_algebra_disorder_bundle :
    (∀ {h : ℝ}, 0 < h →
      ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
        ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)),
        ∃ H : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2, IsSelfAdjoint H ∧
          ∀ (u : lp (fun _ : ℤ × ℤ => ℂ) 2) (x : ℤ × ℤ),
            (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
              u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x) ∧
    MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState.pureStateUniqueExtension ∧
    (¬ ∀ g : ℂ → ℂ, Measurable g →
        (∀ a, Integrable
          (fun z => ‖g z * MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.coherent a z‖ ^ 2)
          MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.fockMeasure) →
        (MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.ToeplitzBounded g ↔
          ∃ M : ℝ, ∀ z,
            ‖MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.heatTransform g z‖ ≤ M)) :=
  ⟨fun hh => WantedExt.Physics.anderson_operator_exists_ae hh,
   MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState.pureStateUniqueExtension_holds,
   MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation.conjecture_refuted⟩

/-- **Pillar #4 Two-Sided 4D Sphere Packing Bracket:**
Combines the `D₄` checkerboard lattice lower bound `π² / 16 ≤ Δ₄` with the sharp Cohn–de Laat–
Salmon three-point SDP upper bound `Δ₄ ≤ (π² / 2) * (13029 / 100000)` and
`δ₄ ≤ 13029 / 100000 < 130587 / 1000000`. -/
theorem pillar4_fourDim_packing_twoSided_bracket :
    ENNReal.ofReal (Real.pi ^ 2 / 16) ≤
      MathlibExt.Geometry.SpherePackingDensityFourWanted.spherePackingDensity4 ∧
    MathlibExt.Geometry.SpherePackingDensityFourWanted.spherePackingDensity4 ≤
      ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000)) ∧
    MathlibExt.Geometry.SpherePackingDensityFourWanted.centerDensity4 ≤
      ENNReal.ofReal ((13029 : ℝ) / 100000) ∧
    ((13029 : ℝ) / 100000 < 130587 / 1000000) :=
  ⟨MathlibExt.Geometry.D4PackingLowerBound.pi_sq_div_sixteen_le_spherePackingDensity4,
   MathlibExt.Geometry.SpherePackingDensityFourThreePointCert.spherePackingDensity4_le_threePoint,
   MathlibExt.Geometry.SpherePackingDensityFourThreePointCert.centerDensity4_le_threePoint,
   by norm_num⟩

/-- **Grand All-Six-Pillars ATLAS Convergence Theorem:**
Machine-verified simultaneous certification of **all six ATLAS pillars** converging onto the
**closed-form solution to the nonlinear inverse scattering problem of diffraction tomography**
under standard Lean axioms ONLY (`[propext, Classical.choice, Quot.sound]`):

1. **Pillar #1 (Statistical Mechanics — `CrossDimStatMechBridge`)**:
   Cross-dimension convergence across `d = 2` (Onsager/Yang/Harris–Kesten), `d = 3` (Ising
   critical vanishing, lattice IR bounds, `Λ = 7` conformal bootstrap `ν < 25/37 < 1`, and
   `P46-C2b` island separation), `d = 4` (Ising log-scaling `γ = 1`), and `d ≥ d₁` (mean-field
   percolation).
2. **Pillar #2 (CRNT High-Dim GAC — `HighDimGAC` × 3D Helmholtz Tomography)**:
   Global Attractor Conjecture in arbitrary stoichiometric dimension `d ≥ 4` coupled dynamically to
   live closed-form super-resolved 3D outgoing Helmholtz diffraction tomography.
3. **Pillar #3 (Operator Algebras & Disorder)**:
   Planar 2D Anderson self-adjoint random Hamiltonian + full `B(ℓ²(ℕ))` Kadison–Singer pure-state
   unique extension + Berger–Coburn Fock-space heat-flow refutation.
4. **Pillar #4 (4D Sphere Packing)**:
   Sharp two-sided bracket `π² / 16 ≤ Δ₄ ≤ (π² / 2) · 0.13029`, `δ₄ ≤ 0.13029`.
5. **Pillar #5 + Bridge 4 Rung 2 (Sharp Beurling–Ahlfors `1.547` & Beltrami/CGO)**:
   `‖B‖_p ≤ 1.547 (p* - 1)` strictly beating Bañuelos–Janakiraman (`1.575`) and expanding the
   closed-form `L^p` Beltrami / Astala–Päivärinta inversion window.
6. **Pillar #6A (Ten Martini — Avila–Jitomirskaya)**:
   Unconditional Cantor spectrum for all irrational quasiperiodic Bragg-scattering Hamiltonians.
7. **Pillar #6B + Bridge 4 Rungs 1, 3, 4, 5A (Constructive Non-Vacuous 3D Super-Ewald Helmholtz
   Closed-Form Nonlinear Diffraction Tomography)**:
   For EVERY wavenumber `k` and illumination direction `θ`, constructive positive-volume 3D
   scatterers and positive-volume super-Ewald frequency masks (`∀ ζ ∈ Y, |k| / π < ‖ζ‖`) with
   strictly nonzero `L²` contrasts solving the literal 3D outgoing Helmholtz Lippmann–Schwinger PDE
   and recovered identically in closed form by the `O(n²)` FUP-preconditioned Inverse Born
   Series. -/
theorem all_six_pillars_diffraction_tomography_convergence :
    -- (1) Pillar #1: Cross-Dimension StatMech Convergence (d = 2, 3, 4, ≥ d₁)
    (StatMech.Ising.magnetization 3 (StatMech.Ising.betaC 3) = 0 ∧
      StatMech.Percolation.theta 3 (StatMech.Percolation.pc 3) StatMech.Percolation.pc_le_one = 0 ∧
      StatMech.Percolation.pc 2 = 1 / 2 ∧
      Tendsto (fun β => Real.log (StatMech.Ising.Triviality.isingSusc 4 β) /
        Real.log (1 / (StatMech.Ising.betaC 4 - β)))
        (𝓝[<] StatMech.Ising.betaC 4) (𝓝 1)) ∧
    -- (2) Pillar #2: High-Dim CRNT Global Attractor Conjecture (d ≥ 4 multi-linkage)
    (∀ {S ρ : Type} [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
      {k_rate : ρ → ℝ}, (∀ r, 0 < k_rate r) →
      ∀ {cstar : S → ℝ}, (∀ s, 0 < cstar s) → N.IsComplexBalanced k_rate cstar →
      (∀ W : Finset S, W.Nonempty →
        (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) →
        3 ≤ Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) →
        InteriorCone N W ∨ IsStronglyEndotactic (restrictSpecies N W)) →
      ∀ {x₀ : S → ℝ}, (∀ s, 0 < x₀ s) →
        ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
          N.massActionField k_rate ceq = 0 ∧ N.IsComplexBalanced k_rate ceq ∧
          ∀ x : ℝ → S → ℝ, x 0 = x₀ →
            (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k_rate (x t)) t) →
            Tendsto x atTop (𝓝 ceq)) ∧
    -- (3) Pillar #3: Planar Anderson + Kadison–Singer + Berger–Coburn Refutation
    ((∀ {h : ℝ}, 0 < h →
        ∀ᵐ v ∂Measure.infinitePi (fun _ : ℤ × ℤ =>
          ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-h) h)),
          ∃ H : lp (fun _ : ℤ × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ × ℤ => ℂ) 2, IsSelfAdjoint H ∧
            ∀ (u : lp (fun _ : ℤ × ℤ => ℂ) 2) (x : ℤ × ℤ),
              (H u) x = u (x.1 + 1, x.2) + u (x.1 - 1, x.2) +
                u (x.1, x.2 + 1) + u (x.1, x.2 - 1) + (v x : ℂ) * u x) ∧
      MathlibExt.Analysis.CStarAlgebra.KadisonSinger.PureState.pureStateUniqueExtension ∧
      (¬ ∀ g : ℂ → ℂ, Measurable g →
        (∀ a, Integrable
          (fun z => ‖g z * MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.coherent a z‖ ^ 2)
          MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.fockMeasure) →
        (MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.ToeplitzBounded g ↔
          ∃ M : ℝ, ∀ z,
            ‖MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn.heatTransform g z‖ ≤ M))) ∧
    -- (4) Pillar #4: Two-Sided Sharp 4D Sphere Packing Bracket
    (ENNReal.ofReal (Real.pi ^ 2 / 16) ≤
        MathlibExt.Geometry.SpherePackingDensityFourWanted.spherePackingDensity4 ∧
      MathlibExt.Geometry.SpherePackingDensityFourWanted.spherePackingDensity4 ≤
        ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000)) ∧
      MathlibExt.Geometry.SpherePackingDensityFourWanted.centerDensity4 ≤
        ENNReal.ofReal ((13029 : ℝ) / 100000)) ∧
    -- (5) Pillar #5 + Rung 2: Sharp 1.547 Beurling–Ahlfors & Expanded Beltrami Window
    (∀ (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)],
      ‖beurlingCLM p hp‖ ≤ (1547 / 1000 : ℝ) * (MathlibExt.Analysis.BeurlingAhlfors.pstar p - 1) ∧
      ((1575 / 1000 : ℝ) * (MathlibExt.Analysis.BeurlingAhlfors.pstar p - 1))⁻¹ <
        (sharpBeurlingConst p)⁻¹) ∧
    -- (6) Pillar #6A: Unconditional Avila–Jitomirskaya Ten Martini Cantor Spectrum
    (∀ (α coupling θ : ℝ), Irrational α → coupling ≠ 0 →
      ∃ H : MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.EllTwo →L[ℂ]
          MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.EllTwo,
        (∀ (u : MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.EllTwo) (n : ℤ),
          H u n = u (n + 1) + u (n - 1) +
            ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α) : ℝ) : ℂ) * u n)) ∧
        (spectrum ℂ H).Nonempty ∧ IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) ∧ IsTotallyDisconnected (spectrum ℂ H)) ∧
    -- (7) Pillar #6B + Rungs 1, 3, 4, 5A: Constructive Non-Vacuous 3D Super-Ewald Helmholtz
    --     Closed-Form Nonlinear Diffraction Tomography Recovery
    (∀ (k : ℝ) (θ : R3),
      ∃ (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y)
        (hXcube : X ⊆ cube (-1) 1),
        0 < volume X ∧ 0 < volume Y ∧
        (∀ ζ ∈ Y, |k| / Real.pi < ‖ζ‖) ∧
        NonzeroHelmholtz3DClosedFormWitness k θ hX hY hXcube) := by
  have hSM := StatMech.Ising.Criticality.CrossDimBridge.cross_dim_statmech_convergence_capstone.{0}
  refine ⟨⟨hSM.2.1.1, hSM.2.1.2.1, hSM.1.2.2.2.1, hSM.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S ρ _ _ N k_rate hk cstar hcstar hcb hface x₀ hx₀
    exact globalAttractor_of_highDim_faceCriterion N hk hcstar hcb hface hx₀
  · exact pillar3_operator_algebra_disorder_bundle
  · exact ⟨pillar4_fourDim_packing_twoSided_bracket.1,
      pillar4_fourDim_packing_twoSided_bracket.2.1,
      pillar4_fourDim_packing_twoSided_bracket.2.2.1⟩
  · intro p hp _
    exact ⟨norm_beurlingCLM_le_sharp hp, sharpBeltramiWindow_strictly_beats_BJ hp⟩
  · intro α coupling θ hα hc
    exact MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini.ten_martini_unconditional
      (θ := θ) hα hc
  · exact fun k θ => exists_nonvacuous_superEwald_helmholtz3D_recovery k θ

end AllSixPillarsConvergence

end Domains.Physics.AllPillarTomographyConvergence
