/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootBernstein

set_option autoImplicit false

open D4Packing.Scalar.Dep D4Packing.Scalar.Dep.Root

-- `E = 1 + r` (one term `(1, 0, [1])`): its Bernstein coefficient of index `(1, 0, 0)` in degree
-- `42` along `r` is `1 + 1/42`, i.e. `bernE = 43` over `C(42, 1) = 42`.
example : bernE [(1, 0, [1])] 0 1 0 = 43 := by decide +kernel
example : MvPolynomial.bernsteinCoeff nDeg (Edep [(1, 0, [1])]) ![1, 0, 0] = 43 / 42 := by
  rw [bernsteinCoeff_Edep (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [show bernE [(1, 0, [1])] 0 1 0 = 43 by decide +kernel]

-- Negative control: the coefficient is not that of `1` (which is `42`, i.e. `1`).
example : bernE [(1, 0, [1])] 0 1 0 ≠ 42 := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.eval_termPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.eval_termPoly

/--
info: 'D4Packing.Scalar.Dep.Root.eval_Edep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.eval_Edep

/--
info: 'D4Packing.Scalar.Dep.Root.bernsteinCoeff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bernsteinCoeff_sum

/--
info: 'D4Packing.Scalar.Dep.Root.choose_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.choose_ratio

/--
info: 'D4Packing.Scalar.Dep.Root.rw'_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rw'_eq_zero

/--
info: 'D4Packing.Scalar.Dep.Root.coef_eq_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.coef_eq_zero

/--
info: 'D4Packing.Scalar.Dep.Root.bernsteinCoeff_termPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bernsteinCoeff_termPoly

/--
info: 'D4Packing.Scalar.Dep.Root.termB_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.termB_eq

/--
info: 'D4Packing.Scalar.Dep.Root.bernsteinCoeff_Edep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bernsteinCoeff_Edep
