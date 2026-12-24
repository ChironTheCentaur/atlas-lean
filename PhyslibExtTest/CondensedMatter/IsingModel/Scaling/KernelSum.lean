/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.KernelSum
public import Mathlib

/-!
# Tests for `Scaling.KernelSum`

* Values of the weights: `wN (3,-4) = 8`, `wJ ((1,0),(0,-2)) = 4`.
* Control for Peetre's direction in `wN_add_le`: the reverse `wN m · wN m' ≤ wN (m+m')` fails at
  `m = (1,0)`, `m' = (-1,0)` (`4 ≤ 1`).
* An instance of `fourSum_le` (`s = 0`, `r = 3`, `l = 5`, `X = wN(i)^{-3}`, `K = wJ^{-5}`).
* An instance of `fourSum_le_of_kbound` with the kernel bound in `kbound_qiu`'s shape.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelSum

open StatMech.Ising.Scaling.KernelSum

example : wN (![3, -4] : Fin 2 → ℤ) = 8 := by
  simp [wN, Fin.sum_univ_two]; norm_num

example : wJ (![1, 0] : Fin 2 → ℤ) ![0, -2] = 4 := by
  simp [wJ, Fin.sum_univ_two]; norm_num

/-- Peetre's inequality cannot be reversed. -/
theorem control_peetre_not_reverse :
    ¬ ∀ m m' : Fin 2 → ℤ, wN m * wN m' ≤ wN (m + m') := by
  intro h
  have := h ![1, 0] ![-1, 0]
  simp [wN, Fin.sum_univ_two] at this
  norm_num at this

/-- An instance of the headline. -/
example : Summable (fun x : Idx =>
    wN x.1.1 ^ (-(3 : ℝ)) * wJ x.2.1 x.2.2 ^ (-(5 : ℝ)) * wN x.1.2 ^ (-(3 : ℝ))) := by
  refine (fourSum_le (X := fun i _ => wN i ^ (-(3 : ℝ))) (Y := fun j _ => wN j ^ (-(3 : ℝ)))
    (K := fun p q => wJ p q ^ (-(5 : ℝ))) (A := 1) (B := 1) (C := 1) (s := 0) (r := 3) (l := 5)
    zero_le_one zero_le_one zero_le_one le_rfl (by norm_num) (by norm_num) ?_ ?_ ?_).1
  · intro i p
    rw [abs_of_pos (Real.rpow_pos_of_pos (wN_pos i) _), Real.rpow_zero, one_mul, mul_one]
  · intro j q
    rw [abs_of_pos (Real.rpow_pos_of_pos (wN_pos j) _), Real.rpow_zero, one_mul, mul_one]
  · intro p q
    rw [abs_of_pos (Real.rpow_pos_of_pos (wJ_pos p q) _), one_mul]

/-- An instance in `kbound_qiu`'s shape (`l = 5`, `C₄ = 2`). -/
example (K₄ : (Fin 4 → ℤ) → ℂ) (hK : ∀ n, ‖K₄ n‖ ≤ 2 / (1 + ∑ i, |(n i : ℝ)|) ^ 5) :
    Summable (fun x : Idx =>
      |wN x.1.1 ^ (-(3 : ℝ)) * ‖K₄ (Fin.append x.2.1 x.2.2)‖ * wN x.1.2 ^ (-(3 : ℝ))|) := by
  refine (fourSum_le_of_kbound (X := fun i _ => wN i ^ (-(3 : ℝ)))
    (Y := fun j _ => wN j ^ (-(3 : ℝ))) (A := 1) (B := 1) (s := 0) (r := 3) (l := 5)
    zero_le_one zero_le_one (by norm_num) le_rfl (by norm_num) (by norm_num) ?_ ?_ hK).1
  · intro i p
    rw [abs_of_pos (Real.rpow_pos_of_pos (wN_pos i) _), Real.rpow_zero, one_mul, mul_one]
  · intro j q
    rw [abs_of_pos (Real.rpow_pos_of_pos (wN_pos j) _), Real.rpow_zero, one_mul, mul_one]

/--
info: 'StatMech.Ising.Scaling.KernelSum.wN_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms wN_add_le

/--
info: 'StatMech.Ising.Scaling.KernelSum.summable_wN_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_wN_rpow

/--
info: 'StatMech.Ising.Scaling.KernelSum.summable_wJ_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms summable_wJ_rpow

/--
info: 'StatMech.Ising.Scaling.KernelSum.fourSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourSum_le

/--
info: 'StatMech.Ising.Scaling.KernelSum.fourSum_le_of_kbound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourSum_le_of_kbound

/--
info: 'StatMech.Ising.Scaling.KernelSum.fourSum_le_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.KernelSum.fourSum_le_of_weights

/--
info: 'StatMech.Ising.Scaling.KernelSum.fourSum_le_of_weights_kbound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.KernelSum.fourSum_le_of_weights_kbound

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.KernelSum
