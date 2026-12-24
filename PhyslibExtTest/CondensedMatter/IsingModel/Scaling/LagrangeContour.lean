/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LagrangeContour

/-! Tests for `LagrangeContour` (Qiu `sec:raw` piece 3c): the bound on a concrete entire
function, the partial-fraction identity at two nodes, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LagrangeContour

open StatMech.Ising.Scaling.LagrangeContour Complex Metric

/-- Partial fractions at the nodes `0, 1`: `1/(z(z-1)) = -1/z + 1/(z-1)`. -/
example (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    (∏ i : Fin 2, (z - ![0, 1] i))⁻¹ = ∑ i : Fin 2, nodeWeight ![(0 : ℂ), 1] i * (z - ![0, 1] i)⁻¹ :=
  inv_prod_eq_sum (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all) (fun i => by fin_cases i <;> simpa)

/-- The bound applies to the constant function `1` at `c = 9` with one node at `c`
(the node bound holding with `M = 0`). -/
example : ‖(fun _ : ℂ => (1 : ℂ)) 9‖ ≤
    1 * (lagrangeB 1 1 ^ 1 * Real.exp (-0) + (1 / 3) ^ 1) :=
  norm_le_lagrange_contour (c := 9) (u := 1) (c₂ := 1) (C := 1) (M := 0) one_pos one_pos
    (differentiableOn_const _) (fun _ _ => by simp) le_rfl (fun _ => 0) (fun _ => by simp)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => by simp)

/--
info: 'StatMech.Ising.Scaling.LagrangeContour.prod_abs_sub_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.LagrangeContour.prod_abs_sub_ge

/--
info: 'StatMech.Ising.Scaling.LagrangeContour.sum_nodeWeight_mul_eq_circleIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.LagrangeContour.sum_nodeWeight_mul_eq_circleIntegral

/--
info: 'StatMech.Ising.Scaling.LagrangeContour.norm_le_lagrange_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.LagrangeContour.norm_le_lagrange_contour

/--
info: 'StatMech.Ising.Scaling.LagrangeContour.norm_le_exp_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.LagrangeContour.norm_le_exp_neg

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LagrangeContour
