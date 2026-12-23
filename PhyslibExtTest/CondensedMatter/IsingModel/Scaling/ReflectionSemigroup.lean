/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ReflectionSpace
public import Mathlib

/-!
# Tests for `Scaling.ReflectionSemigroup` and `Scaling.ReflectionSpace`

* Necessity control for symmetry: on `ℂ²` the nilpotent `T x = 2 x₁ e₀` has bounded orbits
  (`T² = 0`) but `‖T e₁‖ = 2 > 1 = ‖e₁‖`. So `IsSymm T` cannot be dropped from
  `norm_apply_le_of_isSymm_of_bounded`.
* Necessity control for bounded orbits: `T = 2` is symmetric and `‖T 1‖ = 2 > 1`.
* Sharpness: `T = 1` attains `‖T x‖ = ‖x‖`, so the constant `1` cannot be lowered.
* Satisfiability: the trivial semigroup `P t = 1` is an `RPSemigroup`, and its `Q t` is `1`.
* Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ReflectionSemigroup

open StatMech.Ising.Scaling.ReflectionSemigroup
open scoped NNReal

/-- The nilpotent map `x ↦ 2 x₁ e₀` on `ℂ²`. -/
noncomputable def nil2 : Module.End ℂ (EuclideanSpace ℂ (Fin 2)) where
  toFun x := EuclideanSpace.single 0 (2 * x 1)
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i; fin_cases i <;> simp ; ring

theorem nil2_single_zero (c : ℂ) : nil2 (EuclideanSpace.single (0 : Fin 2) c) = 0 := by
  simp [nil2]

/-- Control: the orbit of `e₁` under `nil2` is bounded by `2`. -/
theorem nil2_orbit_bounded (n : ℕ) :
    ‖(nil2 ^ n) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ ≤ 2 := by
  rcases n with _ | _ | n
  · simp
  · simp [nil2]
  · rw [pow_succ, pow_succ, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp]
    have : nil2 (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = EuclideanSpace.single (0 : Fin 2) (2 : ℂ) := by simp [nil2]
    rw [this, nil2_single_zero, map_zero]
    simp

/-- Control: `nil2` is not a contraction at `e₁` although its orbit is bounded. -/
theorem nil2_not_contraction :
    ¬ ‖nil2 (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))‖ ≤ ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ := by
  simp [nil2]

/-- Control: `T = 2` on `ℂ` is symmetric. -/
example : IsSymm ((2 : ℂ) • (1 : Module.End ℂ ℂ)) := fun x y => by
  simp only [LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right]
  rw [show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofReal 2]

/-- Control: `T = 2` is not a contraction. -/
example : ¬ ‖((2 : ℂ) • (1 : Module.End ℂ ℂ)) (1 : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by norm_num

/-- Sharpness: the identity attains the bound. -/
example (x : ℂ) : ‖(1 : Module.End ℂ ℂ) x‖ = ‖x‖ := rfl

/-- The trivial semigroup on `ℂ`. -/
noncomputable def trivialRP : RPSemigroup ℂ where
  P _ := 1
  symm _ := fun _ _ => rfl
  zero := rfl
  add _ _ := by simp
  bounded x := ⟨‖x‖, fun _ => le_rfl⟩
  tendsto x := tendsto_const_nhds

example (t : ℝ≥0) : trivialRP.Q t = 1 := by
  rw [show t = t + 0 by simp, trivialRP.Q_add, trivialRP.Q_zero, mul_one]
  ext y
  induction y using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (trivialRP.Q t).continuous continuous_id
  | ih x => simp [trivialRP]

/-- Use of the headline: the reflection-positive semigroup is strongly continuous. -/
example (y : UniformSpace.Completion ℂ) : Continuous (fun t => trivialRP.Q t y) :=
  trivialRP.continuous_Q_apply y

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_apply_le_of_isSymm_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_apply_le_of_isSymm_of_bounded

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_apply_le_of_adjoint_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_apply_le_of_adjoint_of_bounded

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.continuous_Q_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.continuous_Q_apply

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.isPositive_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.isPositive_Q

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.Q_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.Q_add

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.RPSemigroup.norm_Q_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms RPSemigroup.norm_Q_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.rpSemigroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rpSemigroup

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.norm_slabOS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_slabOS_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.OSVec.norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OSVec.norm_le

/--
info: 'StatMech.Ising.Scaling.ReflectionSemigroup.reflL2_reflL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms reflL2_reflL2

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ReflectionSemigroup
