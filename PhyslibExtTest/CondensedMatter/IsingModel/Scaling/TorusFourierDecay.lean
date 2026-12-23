/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusFourierDecay
public import Mathlib

/-!
# Tests for `Scaling.TorusFourierDecay`

* Control for the `max 1` in `norm_torusCoeff_le_poly`: on the zero-dimensional torus the
  constant `1` has coefficient `1` at `n = 0` and vanishing first derivative, so without `max 1`
  the `l = 1` instance reads `1 ≤ 2/π`.
* Control for the exponent `k * m` in `prod_le_pow_sum`: with exponent `m` the instance
  `k = 2`, `m = 1`, `n = (1,1)` reads `4 ≤ 3`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TorusFourierDecay

open StatMech.Ising.Scaling.TorusFourierDecay Complex MeasureTheory

theorem torusCoeff_one_zero :
    torusCoeff (k := 0) (fun _ => (1 : ℂ)) 0 = 1 := by
  simp [torusCoeff, torusChar, Measure.real, volume_pi]

/-- The hypotheses of `norm_torusCoeff_le_poly` hold for the constant on the 0-torus (`l = 1`,
`M₀ = 1`, `M = 0`). -/
example : ContDiff ℝ 1 (fun _ : Fin 0 → ℝ => (1 : ℂ)) ∧
    Function.support (fun _ : Fin 0 → ℝ => (1 : ℂ)) ⊆ torusBox 0 ∧
    (∀ x, ‖(fun _ : Fin 0 → ℝ => (1 : ℂ)) x‖ ≤ 1) ∧
    ∀ x, ‖iteratedFDeriv ℝ 1 (fun _ : Fin 0 → ℝ => (1 : ℂ)) x‖ ≤ 0 := by
  refine ⟨contDiff_const, fun x _ => ?_, fun x => by simp, fun x => ?_⟩
  · simp [torusBox, Set.mem_Icc]
  · rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp

/-- Control: without the `max 1` the `n = 0`, `l = 1` instance is false. -/
example : ¬ ‖torusCoeff (k := 0) (fun _ => (1 : ℂ)) 0‖ ≤
    (2 * ((0 : ℕ) + 1) / Real.pi) ^ 1 * max 1 0 /
      (1 + ∑ i, |(((0 : Fin 0 → ℤ) i : ℤ) : ℝ)|) ^ 1 := by
  rw [torusCoeff_one_zero]
  norm_num
  rw [div_lt_one Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- Control: `∏ (1+|n_i|)^m ≤ (1+Σ|n_i|)^m` is false (`k = 2`, `m = 1`, `n = (1,1)`). -/
example : ¬ (∏ i : Fin 2, (1 + |((![1, 1] : Fin 2 → ℤ) i : ℝ)|) ^ 1 ≤
    (1 + ∑ i : Fin 2, |((![1, 1] : Fin 2 → ℤ) i : ℝ)|) ^ 1) := by
  simp [Fin.prod_univ_two, Fin.sum_univ_two]
  norm_num

/--
info: 'StatMech.Ising.Scaling.TorusFourierDecay.torusCoeff_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusCoeff_fderiv

/--
info: 'StatMech.Ising.Scaling.TorusFourierDecay.norm_torusCoeff_le_of_iteratedFDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_torusCoeff_le_of_iteratedFDeriv

/--
info: 'StatMech.Ising.Scaling.TorusFourierDecay.norm_torusCoeff_le_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_torusCoeff_le_poly

/--
info: 'StatMech.Ising.Scaling.TorusFourierDecay.norm_torusCoeff_le_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_torusCoeff_le_prod

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.TorusFourierDecay
