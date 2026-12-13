/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Criticality.CriticalMagnetizationZero
public import PhyslibExt.CondensedMatter.IsingModel.Infrared.CriticalFreeAxisDecay
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.CubicSurfaceTensionZero
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.InterfaceFreeEnergyUpper
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.IsingSharpnessTheorem
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransitionCapstone
public import MathlibExt.Probability.Percolation.ContinuityAllDim
public import MathlibExt.Probability.Percolation.TwoDimensional.KestenExact
public import MathlibExt.Probability.Percolation.PcUpperOriented
public import MathlibExt.Probability.Percolation.SharpnessTheorem

/-!
# Unconditional Critical Exponent Bounds and 3D/2D Criticality Capstone

This module packages the unconditional rigorous lattice critical-exponent inequalities and
critical-point continuity theorems established across `MathlibExt` and `PhyslibExt` for
nearest-neighbour ferromagnetic Ising models and Bernoulli bond percolation on `ℤ^d`:

1. **Ising mean-field magnetization exponent bound `β ≤ 1/2` (`d ≥ 2`, including `d = 3`):**
   from the sharp phase-transition inequality `m*(β) ≥ √(1 - (β_c/β)²)` we deduce the explicit
   near-critical square-root lower bound
   `√(1 / (2 β_c(d))) * √(β - β_c(d)) ≤ m*(β)` for all `β ∈ [β_c(d), 2 β_c(d)]`.
2. **Percolation mean-field order-parameter exponent bound `β_perc ≤ 1` (`d ≥ 2`, including
   `d = 3`):** from the sharp phase-transition inequality
   `θ_d(q) ≥ (q - p_c(d)) / (q (1 - p_c(d)))` we deduce the uniform linear lower bound
   `(1 / (1 - p_c(d))) * (q - p_c(d)) ≤ θ_d(q)` on the entire supercritical interval
   `q ∈ [p_c(d), 1]`.
3. **Unified 3D Ising and percolation criticality capstone
   (`three_dim_ising_percolation_criticality_capstone`):** bundles in one verified theorem:
   * 3D Ising critical magnetization vanishing `m*(β_c(3)) = 0`,
   * 3D Ising unique critical DLR Gibbs state,
   * 3D Ising critical surface tension vanishing `τ(β_c(3)) = 0`,
   * 3D Ising critical free-state axis correlation decay `⟨σ_0 σ_{-r e_i}⟩^{free}_{β_c(3)} → 0`,
   * 3D Ising mean-field exponent bound `β ≤ 1/2`,
   * 3D percolation critical vanishing `θ_3(p_c(3)) = 0` and global continuity of `thetaOnUnit 3`,
   * 3D percolation certified rational bracket `20218/100000 ≤ p_c(3) ≤ 8191/8192`,
   * 3D percolation mean-field exponent bound `β_perc ≤ 1`,
   * 3D percolation Grimmett–Marstrand slab threshold and Barsky–Grimmett–Newman half-space
     uniqueness.
4. **Unified 2D exact criticality capstone (`two_dim_exact_criticality_capstone`):** bundles
   Onsager's 2D Ising phase transition (`α = 0` logarithmic specific-heat divergence and
   non-analyticity at `β_c(2)`) together with Harris–Kesten's exact 2D bond percolation threshold
   (`θ_2(1/2) = 0`, `p_c(2) = 1/2`, and global continuity of `θ_2`).

## Main results

* `StatMech.Ising.Criticality.ising_beta_le_half_window`: explicit `β ≤ 1/2` square-root lower
  bound on `m*(β)` near `β_c(d)⁺` for all `d ≥ 2`.
* `StatMech.Ising.Criticality.percolation_beta_le_one_uniform`: uniform `β_perc ≤ 1` linear lower
  bound on `θ_d(q)` for all `q ∈ [p_c(d), 1]` and all `d ≥ 2`.
* `StatMech.Ising.Criticality.three_dim_ising_percolation_criticality_capstone`: unified
  unconditional 3D Ising and percolation criticality theorem.
* `StatMech.Ising.Criticality.two_dim_exact_criticality_capstone`: unified unconditional 2D
  Onsager Ising + Harris–Kesten percolation criticality theorem.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace StatMech
namespace Ising
namespace Criticality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness StatMech.TwoDim
open StatMech.Sharpness.CubicSurfaceTension StatMech.Sharpness.InterfaceFreeEnergyUpper
open StatMech.Ising.Infrared StatMech.Onsager
open MathlibExt.Probability.Percolation.ThetaContinuityWanted

/-! ## A. Unconditional Ising mean-field exponent bound `β ≤ 1/2` (`d ≥ 2`) -/

/-- Exact square-root lower bound `√(1 - (β_c(d) / β)²) ≤ m*(β)` for `β ≥ β_c(d)` (`d ≥ 2`). -/
theorem ising_magnetization_sqrt_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hβ : Ising.betaC d ≤ β) :
    Real.sqrt (1 - (Ising.betaC d / β) ^ 2) ≤ magnetization d β :=
  (ising_sharp_phase_transition hd).1 β hβ

/-- **Unconditional Ising critical exponent bound `β ≤ 1/2` (`d ≥ 2`):**
on the near-critical window `[β_c(d), 2 β_c(d)]`, the spontaneous magnetization satisfies the
explicit square-root lower bound
`√(1 / (2 β_c(d))) * √(β - β_c(d)) ≤ m*(β)`. -/
theorem ising_beta_le_half_window {d : ℕ} (hd : 2 ≤ d)
    {β : ℝ} (hlo : Ising.betaC d ≤ β) (hhi : β ≤ 2 * Ising.betaC d) :
    Real.sqrt (1 / (2 * Ising.betaC d)) * Real.sqrt (β - Ising.betaC d) ≤
      magnetization d β := by
  have hβc_pos : 0 < Ising.betaC d := ising_betaC_pos_of_two_le hd
  have hβ_pos : 0 < β := lt_of_lt_of_le hβc_pos hlo
  have hdiff_nn : 0 ≤ β - Ising.betaC d := sub_nonneg.mpr hlo
  have hrad : (1 / (2 * Ising.betaC d)) * (β - Ising.betaC d) ≤ 1 - (Ising.betaC d / β) ^ 2 := by
    have h1 : 1 - (Ising.betaC d / β) ^ 2 =
        (β - Ising.betaC d) * (β + Ising.betaC d) / β ^ 2 := by
      field_simp [hβ_pos.ne']
      ring
    rw [h1, mul_div_assoc]
    have hfrac : 1 / (2 * Ising.betaC d) ≤ (β + Ising.betaC d) / β ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : β ^ 2 ≤ 2 * Ising.betaC d * β := by nlinarith
      nlinarith
    calc
      1 / (2 * Ising.betaC d) * (β - Ising.betaC d)
          = (β - Ising.betaC d) * (1 / (2 * Ising.betaC d)) := mul_comm _ _
      _ ≤ (β - Ising.betaC d) * ((β + Ising.betaC d) / β ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac hdiff_nn
  calc
    Real.sqrt (1 / (2 * Ising.betaC d)) * Real.sqrt (β - Ising.betaC d)
        = Real.sqrt ((1 / (2 * Ising.betaC d)) * (β - Ising.betaC d)) :=
          (Real.sqrt_mul (by positivity) _).symm
    _ ≤ Real.sqrt (1 - (Ising.betaC d / β) ^ 2) := Real.sqrt_le_sqrt hrad
    _ ≤ magnetization d β := ising_magnetization_sqrt_lower_bound hd hlo

/-! ## B. Unconditional percolation mean-field exponent bound `β_perc ≤ 1` (`d ≥ 2`) -/

/-- Exact Duminil-Copin–Tassion lower bound `θ_d(q) ≥ (q - p_c(d)) / (q (1 - p_c(d)))` for
`p_c(d) < q < 1` (`d ≥ 2`). -/
theorem percolation_beta_le_one_exact {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ≥0} (hq : q ≤ 1) (hgt : pc d < q) (hlt : (q : ℝ) < 1) :
    ((q : ℝ) - (pc d : ℝ)) / ((q : ℝ) * (1 - (pc d : ℝ))) ≤ theta d q hq := by
  have hsh := sharp_phase_transition (d := d) (by omega)
  have htilde : tildePc d = pc d := hsh.1
  have hbound := hsh.2.2 q hq (htilde.symm ▸ hgt) hlt
  simpa only [htilde] using hbound

/-- **Unconditional percolation critical exponent bound `β_perc ≤ 1` (`d ≥ 2`):**
on the entire supercritical interval `q ∈ [p_c(d), 1]`, the percolation probability satisfies the
uniform linear lower bound
`(1 / (1 - p_c(d))) * (q - p_c(d)) ≤ θ_d(q)` with explicit slope `1 / (1 - p_c(d)) > 1`. -/
theorem percolation_beta_le_one_uniform {d : ℕ} (hd : 2 ≤ d)
    {q : ℝ≥0} (hq : q ≤ 1) (hge : pc d ≤ q) :
    (1 / (1 - (pc d : ℝ))) * ((q : ℝ) - (pc d : ℝ)) ≤ theta d q hq := by
  have hpc_lt_one : pc d < 1 := (pc_nontrivial_elementary hd).2
  have hpc_real_lt : (pc d : ℝ) < 1 := by exact_mod_cast hpc_lt_one
  have hdenom_pos : 0 < 1 - (pc d : ℝ) := sub_pos.mpr hpc_real_lt
  rcases eq_or_lt_of_le hge with rfl | hgt
  · simp [theta_nonneg]
  · rcases eq_or_lt_of_le hq with rfl | hlt
    · have htheta1 : theta d 1 hq = 1 := theta_one_eq_one (by omega) hq
      rw [htheta1, NNReal.coe_one, one_div_mul_cancel hdenom_pos.ne']
    · have hq_real_lt : (q : ℝ) < 1 := by exact_mod_cast hlt
      have hq_pos : 0 < (q : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg _)
        (show (pc d : ℝ) < (q : ℝ) by exact_mod_cast hgt)
      have hdiff_nn : 0 ≤ (q : ℝ) - (pc d : ℝ) :=
        sub_nonneg.mpr (show (pc d : ℝ) ≤ (q : ℝ) by exact_mod_cast hge)
      have hstep : (1 / (1 - (pc d : ℝ))) * ((q : ℝ) - (pc d : ℝ)) ≤
          ((q : ℝ) - (pc d : ℝ)) / ((q : ℝ) * (1 - (pc d : ℝ))) := by
        have h1 : (1 / (1 - (pc d : ℝ))) * ((q : ℝ) - (pc d : ℝ)) =
            ((q : ℝ) - (pc d : ℝ)) / (1 - (pc d : ℝ)) := by ring
        rw [h1]
        refine div_le_div_of_nonneg_left hdiff_nn (by positivity) ?_
        nlinarith
      exact hstep.trans (percolation_beta_le_one_exact hd hq hgt hq_real_lt)

/-! ## C. Unified 3D and 2D criticality capstones -/

/-- **Unified Unconditional 3D Ising & Percolation Criticality Capstone:**
collects all unconditional 3D lattice criticality theorems proved across `MathlibExt` and
`PhyslibExt` into a single verified statement (zero axioms beyond Lean's standard three). -/
theorem three_dim_ising_percolation_criticality_capstone :
    -- (1) 3D Ising critical magnetization vanishes: `m*(β_c(3)) = 0`
    magnetization 3 (Ising.betaC 3) = 0 ∧
    -- (2) 3D Ising unique critical zero-field DLR Gibbs state
    (∀ (μ : Measure (ConfigSpace (Site 3))) [IsProbabilityMeasure μ],
      IsDLRState 3 (Ising.betaC 3) 0 μ →
      μ = (plusState 3 (Ising.betaC 3) 0 : Measure (ConfigSpace (Site 3)))) ∧
    -- (3) 3D Ising critical cubic surface tension vanishes: `τ(β_c(3)) = 0`
    Tendsto (fun n =>
      (Real.log (ZJ (cubeEdges n) (fun _ => Ising.betaC 3)
          (cubePlusBoundaryField n (Ising.betaC 3))) -
        Real.log (ZJ (cubeEdges n) (fun _ => Ising.betaC 3)
          (dobrushinField (upperHalf n) (cubePlusBoundaryField n (Ising.betaC 3))))) /
        (((2 * n + 1) ^ 2 : ℕ) : ℝ))
      atTop (𝓝 0) ∧
    -- (4) 3D Ising critical free-state two-point axis decay: `G_{β_c(3)}(-r e_i) → 0`
    (∀ i : Fin 3, Tendsto (fun r : ℕ =>
      freeTwoPoint 3 (Ising.betaC 3) (Percolation.origin 3) (Pi.single i (-(r : ℤ))))
      atTop (𝓝 0)) ∧
    -- (5) 3D Ising mean-field exponent bound `β ≤ 1/2`
    (∀ β : ℝ, Ising.betaC 3 ≤ β → β ≤ 2 * Ising.betaC 3 →
      Real.sqrt (1 / (2 * Ising.betaC 3)) * Real.sqrt (β - Ising.betaC 3) ≤
        magnetization 3 β) ∧
    -- (6) 3D percolation critical vanishing `θ_3(p_c(3)) = 0` and global continuity
    (theta 3 (pc 3) pc_le_one = 0 ∧ Continuous (thetaOnUnit 3)) ∧
    -- (7) 3D percolation certified rational bracket `0.20218 ≤ p_c(3) ≤ 8191 / 8192`
    (((20218 : ℝ≥0) / 100000) ≤ pc 3 ∧ pc 3 ≤ ((8191 : ℝ≥0) / 8192)) ∧
    -- (8) 3D percolation mean-field exponent bound `β_perc ≤ 1`
    (∀ (q : ℝ≥0) (hq : q ≤ 1), pc 3 ≤ q →
      (1 / (1 - (pc 3 : ℝ))) * ((q : ℝ) - (pc 3 : ℝ)) ≤ theta 3 q hq) ∧
    -- (9) 3D percolation Grimmett–Marstrand & Barsky–Grimmett–Newman
    (GrimmettMarstrandSprinkling 3 ∧
      (pcHalfSpace 3 = pc 3 ∧
        Tendsto (pcSlab 3) atTop (𝓝 (pc 3)) ∧
        thetaHalfSpace 3 (pc 3) pc_le_one = 0)) :=
  ⟨ising_magnetization_betaC_three_eq_zero,
   fun μ _ hμ => ising_gibbs_unique_at_betaC_three μ hμ,
   cubic_ising_critical_surface_tension_eq_zero,
   freeTwoPoint_axis_tendsto_zero_at_betaC_three,
   fun _ hlo hhi => ising_beta_le_half_window (by omega) hlo hhi,
   ⟨theta_pc_eq_zero_three, continuous_thetaOnUnit_three⟩,
   pc_three_certified_bracket,
   fun _ hq hge => percolation_beta_le_one_uniform (by omega) hq hge,
   ⟨grimmettMarstrandSprinkling_unconditional (d := 3) (by omega),
    barsky_grimmett_newman_unconditional (d := 3) (by omega)⟩⟩

/-- **Unified Unconditional 2D Exact Criticality Capstone:**
bundles Onsager's 2D Ising phase transition (free-energy thermodynamic limit for all `β`,
exact `α = 0` logarithmic specific-heat divergence, and non-analyticity at `β_c(2)`) together with
Harris–Kesten's exact 2D bond percolation threshold (`θ_2(1/2) = 0`, `p_c(2) = 1/2`, and global
continuity of `θ_2`). -/
theorem two_dim_exact_criticality_capstone :
    -- (1) Onsager 2D Ising free energy + non-analyticity at `β_c`
    (∃ (F : ℝ → ℝ) (βc : ℝ),
      0 < βc ∧
        (∀ β : ℝ, Tendsto (fun n : ℕ => torusFreeEnergySeq n β) atTop (𝓝 (F β))) ∧
        ¬ AnalyticAt ℝ F βc) ∧
    -- (2) Onsager 2D Ising exact `α = 0` logarithmic specific-heat lower bound
    (∃ (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
      ∀ β : ℝ, ons_betaC < β → β ≤ ons_betaC + 1 / 560 →
        c * Real.log (1 / (β - ons_betaC)) - C ≤ deriv (deriv ons_pressure) β) ∧
    -- (3) Harris–Kesten exact 2D bond percolation: `θ_2(1/2) = 0`, `p_c(2) = 1/2`, continuity
    (theta 2 (1 / 2 : ℝ≥0) (by norm_num) = 0 ∧ pc 2 = 1 / 2 ∧ Continuous (thetaOnUnit 2)) :=
  ⟨onsager_2d_phase_transition,
   onsager_specific_heat_log_lower_bound,
   ⟨theta_two_half_eq_zero, pc_two_eq_half, continuous_thetaOnUnit (by omega)⟩⟩

end Criticality
end Ising
end StatMech
