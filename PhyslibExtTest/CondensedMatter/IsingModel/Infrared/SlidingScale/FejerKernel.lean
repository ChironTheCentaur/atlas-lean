/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.FejerKernel
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.FejerKernel`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.FejerKernel

/--
info: 'StatMech.Ising.Infrared.SlidingScale.fejer_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.fejer_ge

/--
info: 'StatMech.Ising.Infrared.SlidingScale.exists_integral_fejer_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.exists_integral_fejer_rpow_le

/--
info: 'StatMech.Ising.Infrared.SlidingScale.integral_fejer_mul_fourierCos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.integral_fejer_mul_fourierCos

open StatMech.Ising.Infrared.SlidingScale in
/-- The tent of width `2` at `0` and `1`. -/
example : tent 2 0 = 1 ∧ tent 2 1 = 1 / 2 := by
  constructor <;> norm_num [tent]

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.FejerKernel
