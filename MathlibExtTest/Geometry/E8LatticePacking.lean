/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.E8LatticePacking

/-!
# The `E₈` lattice packing: API checks

Consumers with the exact binders of the public statements, the headline statements written out
against the Kepler-file definitions, and an axiom audit of every public theorem.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.E8LatticePacking

open MeasureTheory Metric
open scoped Pointwise
open WantedExt.Geometry.E8LatticePacking
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem

noncomputable section

/-- `E₈` in the textbook form: all coordinates in `ℤ` or all in `ℤ + ½`, even coordinate sum. -/
example (x : E 8) : x ∈ e8 ↔
    ((∀ i, ∃ m : ℤ, x i = m) ∨ (∀ i, ∃ m : ℤ, x i = m + 1 / 2)) ∧
      ∃ m : ℤ, ∑ i, x i = 2 * m := mem_e8_iff

/-- Minimal norm `√2`, attained. -/
example : (∀ x ∈ e8, x ≠ 0 → Real.sqrt 2 ≤ ‖x‖) ∧ ∃ x ∈ e8, x ≠ 0 ∧ ‖x‖ = Real.sqrt 2 :=
  e8_minimal_norm

/-- Covolume `1`: a fundamental domain of `E₈` acting by translation, of volume `1`. -/
example : IsAddFundamentalDomain e8 e8Cell volume ∧ volume e8Cell = 1 :=
  ⟨isAddFundamentalDomain_e8Cell, volume_e8Cell⟩

/-- The packing is the unit-ball packing about `√2 · E₈`, in the Kepler file's sense. -/
example : e8Packing = Real.sqrt 2 • (e8 : Set (E 8)) := rfl

example : IsPacking e8Packing := isPacking_e8Packing

/-- The headline: density exactly `π⁴/384`, with `density` the Kepler file's limit superior. -/
example : Filter.limsup (coveredFraction e8Packing) Filter.atTop = Real.pi ^ 4 / 384 :=
  density_e8Packing

example : Real.pi ^ 4 / 384 ≤ Δ 8 := pi_pow_four_div_384_le_Δ_eight

/-- The general density formula, with its exact binders. -/
example {d : ℕ} [NeZero d] {X C : Set (E d)} {D V : ℝ} (hX : IsPacking X)
    (hC : IsFundamentalCell X C D) (hV : 0 < V) (hCV : volume C = ENNReal.ofReal V) :
    density X = (volume (ball (0 : E d) 1)).toReal / V :=
  density_eq_of_isFundamentalCell hX hC hV hCV


/-- info: 'WantedExt.Geometry.E8LatticePacking.isPacking_countable' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isPacking_countable

/-- info: 'WantedExt.Geometry.E8LatticePacking.volume_ball_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms volume_ball_zero

/-- info: 'WantedExt.Geometry.E8LatticePacking.volume_ball_sub_le_count_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms volume_ball_sub_le_count_mul

/-- info: 'WantedExt.Geometry.E8LatticePacking.count_mul_le_volume_ball_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms count_mul_le_volume_ball_add

/-- info: 'WantedExt.Geometry.E8LatticePacking.count_mul_le_volume_covered' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms count_mul_le_volume_covered

/-- info: 'WantedExt.Geometry.E8LatticePacking.volume_covered_le_count_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms volume_covered_le_count_mul

/-- info: 'WantedExt.Geometry.E8LatticePacking.coveredFraction_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coveredFraction_eq

/-- info: 'WantedExt.Geometry.E8LatticePacking.density_eq_of_isFundamentalCell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms density_eq_of_isFundamentalCell

/-- info: 'WantedExt.Geometry.E8LatticePacking.coveredFraction_mem_Icc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coveredFraction_mem_Icc

/-- info: 'WantedExt.Geometry.E8LatticePacking.density_le_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms density_le_one

/-- info: 'WantedExt.Geometry.E8LatticePacking.bddAbove_densities' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bddAbove_densities

/-- info: 'WantedExt.Geometry.E8LatticePacking.density_le_Δ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms density_le_Δ

/-- info: 'WantedExt.Geometry.E8LatticePacking.IsFundamentalCell.smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms IsFundamentalCell.smul

/-- info: 'WantedExt.Geometry.E8LatticePacking.eight_le_sum_sq_of_even' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eight_le_sum_sq_of_even

/-- info: 'WantedExt.Geometry.E8LatticePacking.eight_le_sum_sq_of_odd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eight_le_sum_sq_of_odd

/-- info: 'WantedExt.Geometry.E8LatticePacking.mem_e8_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mem_e8_iff

/-- info: 'WantedExt.Geometry.E8LatticePacking.two_le_norm_sq_of_mem_e8' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_le_norm_sq_of_mem_e8

/-- info: 'WantedExt.Geometry.E8LatticePacking.sqrt_two_le_norm_of_mem_e8' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sqrt_two_le_norm_of_mem_e8

/-- info: 'WantedExt.Geometry.E8LatticePacking.e8Root_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms e8Root_mem

/-- info: 'WantedExt.Geometry.E8LatticePacking.norm_e8Root' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_e8Root

/-- info: 'WantedExt.Geometry.E8LatticePacking.e8_minimal_norm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms e8_minimal_norm

/-- info: 'WantedExt.Geometry.E8LatticePacking.volume_e8Cell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms volume_e8Cell

/-- info: 'WantedExt.Geometry.E8LatticePacking.exists_e8_sub_mem_e8Cell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_e8_sub_mem_e8Cell

/-- info: 'WantedExt.Geometry.E8LatticePacking.e8_eq_of_sub_mem_e8Cell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms e8_eq_of_sub_mem_e8Cell

/-- info: 'WantedExt.Geometry.E8LatticePacking.isFundamentalCell_e8Cell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isFundamentalCell_e8Cell

/-- info: 'WantedExt.Geometry.E8LatticePacking.isAddFundamentalDomain_e8Cell' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isAddFundamentalDomain_e8Cell

/-- info: 'WantedExt.Geometry.E8LatticePacking.isPacking_e8Packing' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms isPacking_e8Packing

/-- info: 'WantedExt.Geometry.E8LatticePacking.volume_ball_one_eight' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms volume_ball_one_eight

/-- info: 'WantedExt.Geometry.E8LatticePacking.density_e8Packing' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms density_e8Packing

/-- info: 'WantedExt.Geometry.E8LatticePacking.pi_pow_four_div_384_le_Δ_eight' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pi_pow_four_div_384_le_Δ_eight

end

end MathlibExtTest.Geometry.E8LatticePacking
