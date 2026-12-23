/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngleCharts
public import Mathlib

/-!
# Tests for `Scaling.AngleCharts`

Necessity controls (each backs a FALSE-statement plant of the gate):
* the real-axis agreement in `eqOn_of_eventuallyEq_real`: `0` and `1` are entire and differ.
* the exponent `2` in `summable_one_add_abs_inv_sq`: `(1 + |n|)⁻¹` is not summable over `ℤ`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngleCharts

open StatMech.Ising.Scaling.AngleCharts

/-- Control: without agreement on the real axis, two entire functions need not agree. -/
example : ¬ Set.EqOn (fun _ : ℂ => (0 : ℂ)) (fun _ => 1) Set.univ := by
  intro h; have := h (Set.mem_univ 0); simp at this

/-- Control: the exponent `2` cannot be lowered to `1`. -/
example : ¬ Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 1)⁻¹ := by
  intro h
  have h2 := (summable_int_iff_summable_nat_and_neg.1 h).1
  have h3 : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) := h2.congr fun n => by
    simp [add_comm]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)

/--
info: 'StatMech.Ising.Scaling.AngleCharts.eqOn_of_eventuallyEq_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eqOn_of_eventuallyEq_real

/--
info: 'StatMech.Ising.Scaling.AngleCharts.eqOn_chart_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eqOn_chart_inter

/--
info: 'StatMech.Ising.Scaling.AngleCharts.entire_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms entire_of_charts

/--
info: 'StatMech.Ising.Scaling.AngleCharts.norm_le_of_charts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_le_of_charts

/--
info: 'StatMech.Ising.Scaling.AngleCharts.differentiableOn_tsum_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms differentiableOn_tsum_pairing

/--
info: 'StatMech.Ising.Scaling.AngleCharts.summable_one_add_abs_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_one_add_abs_inv_sq

/--
info: 'StatMech.Ising.Scaling.AngleCharts.summable_fourierWeight_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_fourierWeight_pair

/--
info: 'StatMech.Ising.Scaling.AngleCharts.pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pairing_bound

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngleCharts
