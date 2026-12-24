/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OffCentreCharts
public import Mathlib

/-!
# Tests for `Scaling.OffCentreCharts`

* Qiu's numbers `b = π/32`, `a₀ = π/3` meet the chart hypotheses.
* A concrete point of the chart, and the shifted rectangle landing in the chart.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OffCentreCharts

open Complex Set
open StatMech.Ising.Scaling.OffCentreCharts StatMech.Ising.Scaling.SlabCost
open scoped Real

example : -(π / 3) ≤ π / 32 ∧ π / 4 < π / 3 - π / 32 := qiu_chart_numbers

example : ((1 : ℝ) : ℂ) ∈ offRect 0 2 1 := ofReal_mem_offRect one_pos ⟨one_pos, one_lt_two⟩

example : (0 : ℂ) + (((0 + 2) / 2 : ℝ) : ℂ) ∈ offRect 0 2 1 :=
  add_mem_offRect (b := 0) (a₀ := 2) (by
    simp only [rect, mem_reProdIm, mem_Ioo, zero_re, zero_im]; norm_num)

example : (0 : ℂ) ∉ offRect (π / 32) (π / 3) 1 := by
  simp only [offRect, mem_reProdIm, mem_Ioo, zero_re, not_and]
  intro h; linarith [Real.pi_pos]

/--
info: 'StatMech.Ising.Scaling.OffCentreCharts.eq_two_of_blocks_offCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_two_of_blocks_offCentre

/--
info: 'StatMech.Ising.Scaling.OffCentreCharts.blockHyp_of_cost_on' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blockHyp_of_cost_on

/--
info: 'StatMech.Ising.Scaling.OffCentreCharts.eq_two_of_cost_offCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_two_of_cost_offCentre

/--
info: 'StatMech.Ising.Scaling.OffCentreCharts.blockFn_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blockFn_shift

/--
info: 'StatMech.Ising.Scaling.OffCentreCharts.eq_two_of_blocksW_offCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.OffCentreCharts.eq_two_of_blocksW_offCentre

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.OffCentreCharts
