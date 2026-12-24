/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SeparatedDensityHolds

/-! Tests for `SeparatedDensity` / `SeparatedDensityZero`: second differences of a quadratic,
membership in `𝒞_k`, a non-separated test is not `SepProdTest`, and the `#print axioms` audit of
the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SeparatedDensityZero

open StatMech.Ising.Scaling.SepDensity

/-- `Δ_h^2 (x ↦ x²) = 2 h²`. -/
example (x h : ℝ) : fdiff (fun y : ℝ => y ^ 2) h 2 x = 2 * h ^ 2 := by
  simp [fdiff, Finset.sum_range_succ]
  ring

/-- `Δ_h^1 f = f(· + h) - f`, at a concrete function. -/
example : fdiff (fun y : ℝ => 3 * y) 2 1 5 = 6 := by
  rw [fdiff_one]; norm_num

/-- Two distinct points of `ℝ` form a configuration of `𝒞_2`. -/
example : (fun i : Fin 2 => fun _ : Fin 1 => (i : ℝ)) ∈ sepSet 1 2 := by
  intro i i' hii h
  have := congrFun h 0
  simp only at this
  exact hii (Fin.ext (by exact_mod_cast this))

/-- The same nonzero test on two labels is not separated at any `δ > 0`. -/
example (δ : ℝ) (hδ : 0 < δ) :
    ¬ SepProdTest δ (fun _ : Fin 2 => fun _ : Fin 1 → ℝ => (1 : ℝ)) := by
  intro h
  have := h.2 0 1 (by decide) 0 0 one_ne_zero one_ne_zero
  rw [dist_self] at this
  linarith

/--
info: 'StatMech.Ising.Scaling.SepDensity.separatedDensity_zero_of_rawDiffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.separatedDensity_zero_of_rawDiffBound

/--
info: 'StatMech.Ising.Scaling.SepDensity.separatedDensity_zero_of_hcutDecay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.separatedDensity_zero_of_hcutDecay

/--
info: 'StatMech.Ising.Scaling.SepDensity.sepRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.sepRep

/--
info: 'StatMech.Ising.Scaling.SepDensity.local_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.local_rep

/--
info: 'StatMech.Ising.Scaling.SepDensity.isingMoment_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.isingMoment_sum

/--
info: 'StatMech.Ising.Scaling.SepDensity.isingMoment_eq_zero_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.isingMoment_eq_zero_of_eq_zero

/--
info: 'StatMech.Ising.Scaling.SepDensity.separatedDensity_zero_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SepDensity.separatedDensity_zero_holds

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SeparatedDensityZero
