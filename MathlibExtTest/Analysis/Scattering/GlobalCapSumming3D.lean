/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GlobalCapSumming3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GlobalCapSumming3D`

* Axiom guards for every declaration of the module.
* `hsum_nonvacuous`: `capHalfNorm_le_sum` on a concrete lens (`x₀ = e₂`, `r = d = 1`, `η = 1/2`,
  `O = id`) for the indicator of the lens, every hypothesis proved.
* `many_cells`: the grid has `(2N + 1)³ ≥ 27` cells for every `h > 0`, so the summing bound is not
  a one-box statement.
* `partition_nonvacuous`: `∑ χ² = 1` at a point of the concrete lens.
-/

open MeasureTheory Set Filter Real
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D
open MathlibExt.Analysis.Scattering.GlobalCapSumming3D

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.continuous_gridChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.continuous_gridChi

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.continuous_gridChiD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.continuous_gridChiD_apply

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_rho_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_rho_le_one

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_gridChi_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_gridChi_le_one

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.rhoC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.rhoC

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.rhoC_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.rhoC_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_deriv_rho_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_deriv_rho_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridG

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridG_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridG_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_norm_gridChiD_sq_le_gridG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_norm_gridChiD_sq_le_gridG

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.mem_gridChi_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.mem_gridChi_mul

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.integral_fourierL2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.integral_fourierL2_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.chart_summing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.chart_summing

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capGrid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capGrid

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.cellIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.cellIdx

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capCells

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.chartBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.chartBound

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridN' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridN

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.gridCells

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capGrid_cellIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capGrid_cellIdx

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_capCells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_capCells

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.continuous_capGrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.continuous_capGrid

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_chart_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.abs_chart_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_gridChi_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_gridChi_chart

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.norm_cap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.norm_cap_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.scaled_capGrid_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.scaled_capGrid_mul

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.unchart_mem_of_scaled_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.unchart_mem_of_scaled_ne

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.scaled_capGrid_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.scaled_capGrid_eq

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capHalfNorm_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.capHalfNorm_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_capGrid_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_capGrid_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_capGrid_sq_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.sum_capGrid_sq_cap

/--
info: 'MathlibExt.Analysis.Scattering.GlobalCapSumming3D.lensCapCoercivity_of_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.GlobalCapSumming3D.lensCapCoercivity_of_grid

/-! ## Controls -/

namespace Ctl

/-- The pole. -/
noncomputable def e₂ : E3 := EuclideanSpace.single 2 1

theorem norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

/-- The indicator of the concrete lens. -/
noncomputable def F₀ : E3 → ℝ := (lensCap e₂ 1 1 (1 / 2)).indicator 1

theorem capFn_F₀ : CapFn e₂ 1 1 (1 / 2) F₀ := by
  refine ⟨measurable_one.indicator measurableSet_lensCap, ⟨1, fun z => ?_⟩, fun z hz => ?_⟩
  · unfold F₀
    by_cases h : z ∈ lensCap e₂ 1 1 (1 / 2)
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  · unfold F₀; exact Set.indicator_of_notMem hz _

theorem hO : (LinearIsometryEquiv.refl ℝ E3) e₂ = (1 : ℝ) • EuclideanSpace.single 2 1 := by
  simp [e₂]

theorem hlens : (1 - (1 : ℝ) ^ 2) * 1 ^ 2 < ((1 + 1) * 1 - 1 / 2) ^ 2 := by norm_num

/-- **`capHalfNorm_le_sum` is not vacuous**: every hypothesis holds on a concrete lens. -/
theorem hsum_nonvacuous (h σ : ℝ) (hh : 0 < h) (hσ : 0 < σ) :
    capHalfNorm 1 (LinearIsometryEquiv.refl ℝ E3) e₂ 1 (3 / 2) h F₀ ≤
      sumConst 1 (gridG σ) (gridG σ) *
        ∑ k ∈ gridCells σ h (3 / 2) ((1 + 1) * 1),
          capHalfNorm 1 (LinearIsometryEquiv.refl ℝ E3) e₂ 1 (3 / 2) h
            (fun y => capGrid σ h (3 / 2) (LinearIsometryEquiv.refl ℝ E3) e₂ 1 k y * F₀ y) := by
  have hc : (3 / 2 : ℝ) = (1 + 1) * 1 - 1 / 2 := by norm_num
  have hρ : 0 < (((1 + 1) * 1 - 1 / 2) ^ 2 - (1 - (1 : ℝ) ^ 2) * 1 ^ 2) / (2 * 1 * 1) := by
    norm_num
  refine capHalfNorm_le_sum one_pos hσ hh hρ norm_e₂ zero_le_one (fun z hz => ?_) capFn_F₀
  exact lens_third_coord one_pos norm_e₂ one_pos (by norm_num) hO hz

/-- The grid has at least `27` cells. -/
theorem many_cells (σ h c T : ℝ) (hσ : 0 < σ) (hT : 0 ≤ T) (hh : 0 < h) :
    27 ≤ (gridCells σ h c T).card := by
  rw [gridCells, capCells, Finset.card_map, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_coe, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hB : 0 ≤ chartBound h c T / σ := by unfold chartBound; positivity
  have h1 : 1 ≤ gridN σ (chartBound h c T) := by
    unfold gridN; have := Int.ceil_nonneg hB; omega
  have h3 : 3 ≤ (gridN σ (chartBound h c T) + 1 - -gridN σ (chartBound h c T)).toNat := by omega
  calc 27 = 3 ^ 3 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_left h3 3

/-- **The partition is `1` on the lens**: at the pole point `e₂` of the concrete lens. -/
theorem partition_nonvacuous (σ h : ℝ) (hσ : 0 < σ) (hh : 0 < h) :
    e₂ ∈ lensCap e₂ 1 1 (1 / 2) ∧
      ∑ k ∈ gridCells σ h (3 / 2) ((1 + 1) * 1),
        capGrid σ h (3 / 2) (LinearIsometryEquiv.refl ℝ E3) e₂ 1 k e₂ ^ 2 = 1 := by
  have hm : e₂ ∈ lensCap e₂ 1 1 (1 / 2) := by
    have h2 : ‖e₂ + (1 : ℝ) • e₂‖ = 2 := by
      rw [one_smul, ← two_smul ℝ e₂, norm_smul, norm_e₂]; norm_num
    refine ⟨norm_e₂.le, ?_⟩
    rw [h2]; norm_num
  exact ⟨hm, sum_capGrid_sq_cap hσ hh norm_e₂ zero_le_one hm⟩

end Ctl

/--
info: '_private.MathlibExtTest.Analysis.Scattering.GlobalCapSumming3D.0.Ctl.hsum_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Ctl.hsum_nonvacuous
