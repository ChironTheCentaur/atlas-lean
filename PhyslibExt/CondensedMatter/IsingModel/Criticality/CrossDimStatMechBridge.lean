/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.CriticalExponentBounds
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHighOrder
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalExponents2D
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.SpecificHeatSharp
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.YangLatticeMagnetizationUncond
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising3DPointwiseIR
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.Ising4DLogScalingUncond
public import MathlibExt.Probability.Percolation.HighDimPercolationZeroProp

/-!
# Cross-Dimension Statistical Mechanics Convergence Bridge (`d = 2 ↔ d = 3 ↔ d = 4 ↔ d ≥ d₁`)

This module unifies the rigorous lattice statistical-mechanics criticality and conformal-bootstrap
theorems proved across `MathlibExt` and `PhyslibExt` into a single cross-dimensional convergence
bridge spanning four dimensional regimes:

1. **Exact `d = 2` criticality (`two_dim_exact_exponents_capstone`):**
   * Onsager self-duality `β_c* = β_c`, linear mass-gap vanishing `m(β) / (β_c - β) → 4`, and
     correlation-length exponent `ν = 1` (`ons_nu_eq_one`);
   * Unconditional Yang lattice spontaneous magnetization `m*(β) = (1 - sinh(2β)⁻⁴)^{1/8}` above
     `β_c`, with exponent `β = 1/8` and amplitude `2^{7/16}`
     (`ising2D_magnetization_log_div_log_tendsto_uncond`);
   * Sharp Onsager specific-heat logarithmic divergence `p''(β) / log(1/(β - β_c)) → 8/π` (`α = 0`,
     `onsager_second_deriv_div_log_tendsto`) and free-energy non-analyticity;
   * Harris–Kesten exact 2D bond percolation `θ_2(1/2) = 0`, `p_c(2) = 1/2`, and global continuity.

2. **Unconditional `d = 3` lattice criticality, infrared bounds, and `Λ = 7` bootstrap separation
   (`three_dim_ir_and_lambda7_bridge`):**
   * Unconditional 3D Ising critical magnetization vanishing `m*(β_c(3)) = 0`, unique critical
     zero-field DLR state, critical surface-tension vanishing, and Ising/percolation mean-field
     exponent inequalities `β ≤ 1/2` and `β_perc ≤ 1`;
   * Unconditional 3D critical two-point infrared bounds (`ising3d_critical_ball_le`,
     `ising3d_critical_ball_ge`, `ising3d_shellUpperPowerLaw_zero`, and two-sided integrated scaling
     forcing `η ∈ [0, 1]`);
   * Unconditional `Λ = 7` genuine 3D `SO(4, 1)` conformal bootstrap bound
     `Δ_ε < 38/25` and `ν < 25/37 < 1` (`bootstrap3d_ising_lambda7_gap_and_nu_bound`), strictly
     separating 3D Ising `ν` from exact 2D Onsager `ν = 1`.

3. **3D Ising `P46-C2b` bootstrap island box & cross-dimension universality separation
   (`Ising3DBootstrapIslandBox`, `ising3d_island_cross_dim_separation`):**
   * Self-contained open-hypothesis interface matching the `Λ = 15` `P46-C2b` target box
     `(517/1000, 5184/10000] × (7/5, 57/40)`, proving all six 3D CFT exponent brackets
     `(η, ν, α, β, γ, δ)`, all exact 3D scaling laws (Josephson, Rushbrooke, Fisher, Widom,
     Buckingham–Gunton), strict compatibility `η ∈ (0, 1/4) ⊆ [0, 1]` with the unconditional
     lattice IR interval, strict improvement `ν < 40/63 < 25/37` over `Λ = 7`, and strict
     separation from both 2D Onsager `(0, 1/8, 7/4, 15, 1/4, 1)` and 4D/high-dim mean-field
     `(0, 1/2, 1, 3, 0, 1/2)`.

4. **Unconditional `d = 4` logarithmic scaling and `d ≥ d₁` mean-field percolation
   (`upper_critical_and_high_dim_bridge`, `cross_dim_statmech_convergence_capstone`):**
   * Unconditional 4D Ising logarithmic susceptibility window and `γ = 1` up to logarithms
     (`ising4dSusc_log_window_uncond`, `ising4dSusc_log_ratio_tendsto_one_uncond`);
   * Unconditional zero-`Prop` Hara–Slade mean-field percolation (`hdz_highDimPercolation`:
     `∃ d₁, ∀ d ≥ d₁, hdp_MeanFieldExponents d`) and all-dimension continuity of `θ_d(p)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators

namespace StatMech
namespace Ising
namespace Criticality
namespace CrossDimBridge

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness StatMech.TwoDim
open StatMech.Onsager StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Triviality
open StatMech.Ising.Criticality.Bootstrap3D
open MathlibExt.Probability.Percolation.ThetaContinuityWanted

/-! ## A. Unconditional `d = 2` exact criticality capstone -/

/-- **Complete unconditional 2D exact criticality capstone:** bundles Onsager's exact `ν = 1`,
Yang's unconditional lattice magnetization `β = 1/8` (with amplitude `2^{7/16}`), Onsager's sharp
logarithmic specific heat `α = 0` (`p''(β) / log(1/(β - β_c)) → 8/π`), free-energy non-analyticity,
and Harris–Kesten exact 2D bond percolation (`θ_2(1/2) = 0`, `p_c(2) = 1/2`). -/
theorem two_dim_exact_exponents_capstone :
    -- (1) Exact Kramers–Wannier self-duality and `ν = 1`
    (ons_dualBeta ons_betaC = ons_betaC ∧
      Tendsto (fun β => ons_massGap β / (ons_betaC - β)) (𝓝[<] ons_betaC) (𝓝 4) ∧
      Tendsto (fun β => Real.log (ons_corrLength β) / Real.log (1 / (ons_betaC - β)))
        (𝓝[<] ons_betaC) (𝓝 1)) ∧
    -- (2) Unconditional Yang lattice spontaneous magnetization and `β = 1/8`
    ((∀ β : ℝ, ons_betaC < β → Ising.magnetization 2 β = yangMagnetization β) ∧
      Tendsto (fun β => Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
        (𝓝[>] ons_betaC) (𝓝 yangAmplitude) ∧
      Tendsto (fun β => Real.log (Ising.magnetization 2 β) / Real.log (β - ons_betaC))
        (𝓝[>] ons_betaC) (𝓝 (1 / 8))) ∧
    -- (3) Sharp Onsager specific heat `α = 0` (`8 / π` log divergence) & non-analyticity
    (Tendsto (fun β : ℝ => deriv (deriv ons_pressure) β / Real.log (1 / (β - ons_betaC)))
        (𝓝[>] ons_betaC) (𝓝 (8 / Real.pi)) ∧
      (∃ (F : ℝ → ℝ) (βc : ℝ), 0 < βc ∧
        (∀ β : ℝ, Tendsto (fun n : ℕ => torusFreeEnergySeq n β) atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc)) ∧
    -- (4) Exact Harris–Kesten 2D bond percolation
    (theta 2 (1 / 2 : ℝ≥0) (by norm_num) = 0 ∧ pc 2 = 1 / 2 ∧ Continuous (thetaOnUnit 2)) :=
  ⟨⟨ons_dualBeta_betaC, ons_massGap_slope_tendsto, ons_nu_eq_one⟩,
   ⟨fun _ hβ => ising2D_magnetization_eq_yang_uncond hβ,
    ising2D_magnetization_div_rpow_tendsto_uncond,
    ising2D_magnetization_log_div_log_tendsto_uncond⟩,
   ⟨onsager_second_deriv_div_log_tendsto, onsager_2d_phase_transition⟩,
   ⟨theta_two_half_eq_zero, pc_two_eq_half, continuous_thetaOnUnit (by omega)⟩⟩

/-! ## B. Unconditional `d = 3` lattice IR bounds & `Λ = 7` conformal bootstrap bridge -/

/-- **Unconditional 3D lattice IR + `Λ = 7` bootstrap separation bridge:** combines the
unconditional 3D critical magnetization/DLR/percolation theorems, two-sided 3D critical ball and
pointwise shell infrared bounds (`η ∈ [0, 1]` under two-sided integrated scaling and `G(x) ≤ C / r`
on shells), and the genuine `Λ = 7` 3D `SO(4, 1)` bootstrap bound `ν < 25/37 < 1` separating 3D
Ising from 2D Onsager `ν = 1`. -/
theorem three_dim_ir_and_lambda7_bridge :
    -- (1) Unconditional 3D lattice critical magnetization vanishing and unique DLR state
    (magnetization 3 (Ising.betaC 3) = 0 ∧
      ∀ (μ : Measure (ConfigSpace (Site 3))) [IsProbabilityMeasure μ],
        IsDLRState 3 (Ising.betaC 3) 0 μ →
        μ = (plusState 3 (Ising.betaC 3) 0 : Measure (ConfigSpace (Site 3)))) ∧
    -- (2) Unconditional 3D Ising `β ≤ 1/2` and percolation `θ_3(p_c) = 0`, `β_perc ≤ 1`
    ((∀ β : ℝ, Ising.betaC 3 ≤ β → β ≤ 2 * Ising.betaC 3 →
        Real.sqrt (1 / (2 * Ising.betaC 3)) * Real.sqrt (β - Ising.betaC 3) ≤
          magnetization 3 β) ∧
      theta 3 (pc 3) pc_le_one = 0 ∧ Continuous (thetaOnUnit 3)) ∧
    -- (3) Unconditional 3D critical IR bounds: ball upper/lower, pointwise shell `η = 0`,
    --     and two-sided integrated scaling forcing `η ∈ [0, 1]`
    ((∃ C : ℝ, 0 < C ∧ ∀ R : ℕ,
        ∑ z ∈ boxFinset 3 R, freePhysTwoPoint 3 (Ising.betaC 3) z ≤
          C * ((2 * R + 1 : ℝ) ^ 2)) ∧
      (∀ R : ℕ, ((R : ℝ) + 1) / (6 * Real.tanh (Ising.betaC 3)) ≤
        ∑ z ∈ boxFinset 3 R, freePhysTwoPoint 3 (Ising.betaC 3) z) ∧
      ShellUpperPowerLaw 3 (Ising.betaC 3) 0 ∧
      (∀ η : ℝ, BallLowerPowerLaw 3 (Ising.betaC 3) η →
        BallUpperPowerLaw 3 (Ising.betaC 3) η → η ∈ Icc (0 : ℝ) 1)) ∧
    -- (4) Unconditional `Λ = 7` 3D conformal bootstrap: `Δ_ε < 38/25` and `ν < 25/37 < 1`
    (∀ S : Unitary3DCrossingSolution7 ising3dDeltaSigma,
      ∃ i : S.ι, S.spin i = 0 ∧ S.dim i < (38 : ℝ) / 25 ∧
        1 / (3 - S.dim i) < (25 : ℝ) / 37 ∧ 1 / (3 - S.dim i) < 1) := by
  refine ⟨⟨ising_magnetization_betaC_three_eq_zero,
      fun μ _ hμ => ising_gibbs_unique_at_betaC_three μ hμ⟩,
    ⟨fun _ hlo hhi => ising_beta_le_half_window (by omega) hlo hhi,
      theta_pc_eq_zero_three, continuous_thetaOnUnit_three⟩,
    ⟨ising3d_critical_ball_le, ising3d_critical_ball_ge, ising3d_shellUpperPowerLaw_zero,
      fun _ hlo hup => ising3d_eta_mem_Icc_of_ball_two_sided hlo hup⟩,
    fun S => ?_⟩
  obtain ⟨i, hspin, hdim, hnu⟩ := bootstrap3d_ising_lambda7_gap_and_nu_bound S
  exact ⟨i, hspin, hdim, hnu, lt_trans hnu (by norm_num)⟩

/-! ## C. 3D Ising `P46-C2b` bootstrap island box & cross-dimension exponent separation -/

/-- Exact `P46-C2b` 3D Ising bootstrap target box
`(517/1000, 5184/10000] × (7/5, 57/40)`, matching `Bootstrap3DIsingSectorCapstone` on PR #460. -/
def Ising3DBootstrapIslandBox (ds de : ℝ) : Prop :=
  (517 : ℝ) / 1000 < ds ∧ ds ≤ (5184 : ℝ) / 10000 ∧
    (7 : ℝ) / 5 < de ∧ de < (57 : ℝ) / 40

/-- 3D CFT anomalous dimension `η = 2 Δ_σ - 1`. -/
def cftEta (ds : ℝ) : ℝ := 2 * ds - 1

/-- 3D CFT correlation-length exponent `ν = 1 / (3 - Δ_ε)`. -/
noncomputable def cftNu (de : ℝ) : ℝ := 1 / (3 - de)

/-- 3D CFT specific-heat exponent `α = (3 - 2 Δ_ε) / (3 - Δ_ε)`. -/
noncomputable def cftAlpha (de : ℝ) : ℝ := 2 - 3 * cftNu de

/-- 3D CFT magnetization exponent `β = Δ_σ / (3 - Δ_ε)`. -/
noncomputable def cftBeta (ds de : ℝ) : ℝ := ds * cftNu de

/-- 3D CFT susceptibility exponent `γ = (3 - 2 Δ_σ) / (3 - Δ_ε)`. -/
noncomputable def cftGamma (ds de : ℝ) : ℝ := (2 - cftEta ds) * cftNu de

/-- 3D CFT critical-isotherm exponent `δ = (3 - Δ_σ) / Δ_σ`. -/
noncomputable def cftDelta (ds : ℝ) : ℝ := (3 - ds) / ds

/-- Exact 3D scaling laws for any scaling dimensions `(ds, de)` with `ds ≠ 0`. -/
theorem cft_three_dim_scaling_laws {ds de : ℝ} (hds : ds ≠ 0) :
    cftAlpha de + 3 * cftNu de = 2 ∧
    cftAlpha de + 2 * cftBeta ds de + cftGamma ds de = 2 ∧
    cftGamma ds de = (2 - cftEta ds) * cftNu de ∧
    cftGamma ds de = cftBeta ds de * (cftDelta ds - 1) ∧
    3 * (cftDelta ds - 1) / (cftDelta ds + 1) = 2 - cftEta ds := by
  refine ⟨by unfold cftAlpha; ring,
    by unfold cftAlpha cftBeta cftGamma cftEta; ring,
    rfl,
    ?_,
    ?_⟩
  · unfold cftGamma cftBeta cftEta cftDelta
    field_simp [hds]; ring
  · unfold cftDelta cftEta
    have hsum : (3 - ds) / ds + 1 = 3 / ds := by field_simp [hds]; ring
    rw [hsum]
    field_simp [hds]; ring

/-- **Sharp six-exponent brackets and strict cross-dimension separation from the `P46-C2b` box:**
every `(Δ_σ, Δ_ε)` in `Ising3DBootstrapIslandBox` satisfies:
1. All six certified rational intervals matching `Bootstrap3DIsingSectorCapstone`;
2. Strict compatibility `η ∈ (0, 1/4) ⊆ [0, 1]` with the unconditional 3D lattice IR window and
   strict improvement `ν < 40/63 < 25/37 < 1` over both `Λ = 7` bootstrap and 2D Onsager;
3. Strict separation of all six exponents from both 2D Onsager `(0, 1/8, 7/4, 15, 1/4, 1)` and
   4D/high-dim mean-field `(0, 1/2, 1, 3, 0, 1/2)`. -/
theorem ising3d_island_cross_dim_separation {ds de : ℝ}
    (hB : Ising3DBootstrapIslandBox ds de) :
    -- (1) Sharp certified rational brackets on all 6 exponents
    ((17 / 500 < cftEta ds ∧ cftEta ds ≤ 46 / 1250) ∧
      (5 / 8 < cftNu de ∧ cftNu de < 40 / 63) ∧
      (2 / 21 < cftAlpha de ∧ cftAlpha de < 1 / 8) ∧
      (517 / 1600 < cftBeta ds de ∧ cftBeta ds de < 288 / 875) ∧
      (1227 / 1000 < cftGamma ds de ∧ cftGamma ds de < 1966 / 1575) ∧
      (517 / 108 ≤ cftDelta ds ∧ cftDelta ds < 2483 / 517)) ∧
    -- (2) Strict separation from 2D Onsager `(0, 1/8, 7/4, 15, 1/4, 1)`, 4D mean-field
    --     `(0, 1/2, 1, 3, 0, 1/2)`, and `Λ = 7` upper bound `25/37`, plus `η ∈ [0, 1]`
    ((0 < cftAlpha de) ∧
      (1 / 8 < cftBeta ds de ∧ cftBeta ds de < 1 / 2) ∧
      (1 < cftGamma ds de ∧ cftGamma ds de < 7 / 4) ∧
      (3 < cftDelta ds ∧ cftDelta ds < 15) ∧
      (0 < cftEta ds ∧ cftEta ds < 1 / 4 ∧ cftEta ds ∈ Icc (0 : ℝ) 1) ∧
      (1 / 2 < cftNu de ∧ cftNu de < 25 / 37 ∧ cftNu de < 1)) := by
  obtain ⟨hs0, hs1, he0, he1⟩ := hB
  have hη0 : 17 / 500 < cftEta ds := by unfold cftEta; linarith
  have hη1 : cftEta ds ≤ 46 / 1250 := by unfold cftEta; linarith
  have hpos3 : 0 < 3 - de := by linarith
  have hν0 : 5 / 8 < cftNu de := by
    unfold cftNu; rw [div_lt_div_iff₀ (by norm_num) hpos3]; linarith
  have hν1 : cftNu de < 40 / 63 := by
    unfold cftNu; rw [div_lt_div_iff₀ hpos3 (by norm_num)]; linarith
  have hα0 : 2 / 21 < cftAlpha de := by unfold cftAlpha; linarith
  have hα1 : cftAlpha de < 1 / 8 := by unfold cftAlpha; linarith
  have hβ0 : 517 / 1600 < cftBeta ds de := by unfold cftBeta; nlinarith
  have hβ1 : cftBeta ds de < 288 / 875 := by unfold cftBeta; nlinarith
  have hγ_eq : cftGamma ds de = (3 - 2 * ds) * cftNu de := by
    unfold cftGamma cftEta; ring
  have hγ0 : 1227 / 1000 < cftGamma ds de := by rw [hγ_eq]; nlinarith
  have hγ1 : cftGamma ds de < 1966 / 1575 := by rw [hγ_eq]; nlinarith
  have hds_pos : 0 < ds := by linarith
  have hδ0 : 517 / 108 ≤ cftDelta ds := by
    unfold cftDelta; rw [le_div_iff₀ hds_pos]; linarith
  have hδ1 : cftDelta ds < 2483 / 517 := by
    unfold cftDelta; rw [div_lt_iff₀ hds_pos]; linarith
  exact ⟨⟨⟨hη0, hη1⟩, ⟨hν0, hν1⟩, ⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, ⟨hδ0, hδ1⟩⟩,
    ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
     ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩⟩,
     ⟨by linarith, by linarith, by linarith⟩⟩⟩

/-! ## D. Unconditional `d = 4` log scaling, `d ≥ d₁` mean-field percolation & master bridge -/

/-- **Upper-critical `d = 4` and high-dimensional `d ≥ d₁` mean-field bridge (unconditional):**
combines the Aizenman–Graham 4D Ising logarithmic susceptibility window and `γ = 1` up to logs,
the zero-`Prop` Hara–Slade mean-field percolation exponents for all `d ≥ d₁`, and all-dimension
continuity of `θ_d(p)` away from `p_c(d)` (and at `p_c(d)` for all `d ≥ 2`). -/
theorem upper_critical_and_high_dim_bridge :
    -- (1) Unconditional 4D Ising logarithmic susceptibility window and `γ = 1`
    ((∃ β₁ c A K : ℝ, 0 < β₁ ∧ β₁ < Ising.betaC 4 ∧ 0 < c ∧ 0 ≤ A ∧ 0 ≤ K ∧
        ∀ β ∈ Ico β₁ (Ising.betaC 4),
          1 / (8 * (Ising.betaC 4 - β)) ≤ isingSusc 4 β ∧
            isingSusc 4 β ≤ 2 / (c * (Ising.betaC 4 - β)) *
              (A + K * Real.log (2 * K / (c * (Ising.betaC 4 - β))))) ∧
      Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
        (𝓝[<] Ising.betaC 4) (𝓝 1)) ∧
    -- (2) Unconditional zero-`Prop` Hara–Slade mean-field percolation (`d ≥ d₁`)
    (∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d) ∧
    -- (3) Unconditional continuity of `θ_d(p)` across all dimensions `d : ℕ`
    ((∀ d : ℕ, ContinuousOn (thetaOnUnit d) {p | p.1 ≠ pc d}) ∧
      (∀ d : ℕ, 2 ≤ d → ContinuousAt (thetaOnUnit d) ⟨pc d, pc_le_one⟩)) :=
  ⟨⟨ising4dSusc_log_window_uncond, ising4dSusc_log_ratio_tendsto_one_uncond⟩,
   hdz_highDimPercolation,
   ⟨theta_continuousOn_ne_pc_all_dim, fun _ hd => theta_continuousAt_pc_of_two_le hd⟩⟩

/-- **Master Cross-Dimension Statistical Mechanics Convergence Capstone (`d = 2, 3, 4, ≥ d₁`):**
packages in a single unconditional theorem (with explicit open-hypothesis slot for the `P46-C2b`
3D bootstrap island box):
1. `d = 2`: exact Onsager `ν = 1`, Yang lattice `β = 1/8`, sharp Onsager specific heat `α = 0`,
   and Harris–Kesten `p_c(2) = 1/2`, `θ_2(1/2) = 0`;
2. `d = 3`: unconditional `m*(β_c(3)) = 0`, unique critical DLR state, two-sided critical IR
   bounds (`η ∈ [0, 1]`), and `Λ = 7` bootstrap `ν < 25/37 < 1`;
3. `d = 3` (`P46-C2b` island box): six-exponent brackets, exact 3D scaling laws, and strict
   separation from both 2D Onsager and 4D/high-dim mean-field classes;
4. `d = 4` & `d ≥ d₁`: unconditional 4D logarithmic susceptibility `γ = 1`, unconditional
   zero-`Prop` Hara–Slade mean-field percolation for `d ≥ d₁`, and all-dimension `θ_d`
   continuity. -/
theorem cross_dim_statmech_convergence_capstone :
    -- (1) `d = 2`: exact `ν = 1`, `β = 1/8`, `α = 0` (`8/π` log), and `p_c(2) = 1/2`
    (Tendsto (fun β => Real.log (ons_corrLength β) / Real.log (1 / (ons_betaC - β)))
        (𝓝[<] ons_betaC) (𝓝 1) ∧
      Tendsto (fun β => Real.log (Ising.magnetization 2 β) / Real.log (β - ons_betaC))
        (𝓝[>] ons_betaC) (𝓝 (1 / 8)) ∧
      Tendsto (fun β : ℝ => deriv (deriv ons_pressure) β / Real.log (1 / (β - ons_betaC)))
        (𝓝[>] ons_betaC) (𝓝 (8 / Real.pi)) ∧
      pc 2 = 1 / 2 ∧ theta 2 (1 / 2 : ℝ≥0) (by norm_num) = 0) ∧
    -- (2) `d = 3`: unconditional criticality, IR `η ∈ [0, 1]`, and `Λ = 7` `ν < 25/37 < 1`
    (magnetization 3 (Ising.betaC 3) = 0 ∧
      theta 3 (pc 3) pc_le_one = 0 ∧
      (∀ η : ℝ, BallLowerPowerLaw 3 (Ising.betaC 3) η →
        BallUpperPowerLaw 3 (Ising.betaC 3) η → η ∈ Icc (0 : ℝ) 1) ∧
      (∀ S : Unitary3DCrossingSolution7 ising3dDeltaSigma,
        ∃ i : S.ι, S.spin i = 0 ∧ 1 / (3 - S.dim i) < (25 : ℝ) / 37 ∧ 1 / (3 - S.dim i) < 1)) ∧
    -- (3) `d = 3` (`P46-C2b` island box): strict separation across all 6 exponents
    (∀ ds de : ℝ, Ising3DBootstrapIslandBox ds de →
      0 < cftAlpha de ∧
      (1 / 8 < cftBeta ds de ∧ cftBeta ds de < 1 / 2) ∧
      (1 < cftGamma ds de ∧ cftGamma ds de < 7 / 4) ∧
      (3 < cftDelta ds ∧ cftDelta ds < 15) ∧
      (0 < cftEta ds ∧ cftEta ds < 1 / 4 ∧ cftEta ds ∈ Icc (0 : ℝ) 1) ∧
      (1 / 2 < cftNu de ∧ cftNu de < 25 / 37 ∧ cftNu de < 1)) ∧
    -- (4) `d = 4` & `d ≥ d₁`: unconditional 4D `γ = 1` up to logs & high-dim mean-field percolation
    (Tendsto (fun β => Real.log (isingSusc 4 β) / Real.log (1 / (Ising.betaC 4 - β)))
        (𝓝[<] Ising.betaC 4) (𝓝 1) ∧
      (∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d) ∧
      (∀ d : ℕ, ContinuousOn (thetaOnUnit d) {p | p.1 ≠ pc d})) := by
  refine ⟨⟨ons_nu_eq_one, ising2D_magnetization_log_div_log_tendsto_uncond,
      onsager_second_deriv_div_log_tendsto, pc_two_eq_half, theta_two_half_eq_zero⟩,
    ⟨ising_magnetization_betaC_three_eq_zero, theta_pc_eq_zero_three,
      fun _ hlo hup => ising3d_eta_mem_Icc_of_ball_two_sided hlo hup,
      fun S => by
        obtain ⟨i, hspin, _, hnu⟩ := bootstrap3d_ising_lambda7_gap_and_nu_bound S
        exact ⟨i, hspin, hnu, lt_trans hnu (by norm_num)⟩⟩,
    fun ds de hB => (ising3d_island_cross_dim_separation hB).2,
    ⟨ising4dSusc_log_ratio_tendsto_one_uncond, hdz_highDimPercolation,
      theta_continuousOn_ne_pc_all_dim⟩⟩

end CrossDimBridge
end Criticality
end Ising
end StatMech
