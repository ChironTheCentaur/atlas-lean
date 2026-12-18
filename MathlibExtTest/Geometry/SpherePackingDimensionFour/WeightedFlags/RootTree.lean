/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootTree

set_option autoImplicit false

open D4Packing.Scalar.Dep D4Packing.Scalar.Dep.Root

-- The box of a path: `true` first halves `B` (upper half), then `false` halves `ξ` (lower half).
example : boxOf [true, false] = (0, 1 / 2, 1 / 2, 1 / 2) := by decide +kernel
example : (LeafTree.node (.leaf 1 0) (.leaf 2 (1 / 2))).leaves =
    [([false], 1, 0), ([true], 2, 1 / 2)] := by decide +kernel

-- The one-leaf tree with no cut passes its corner check at `θ = 0`.
example : (LeafTree.leaf 4096 0).cornersOK = true := by decide +kernel

-- Negative controls: at the corner `ξ = B = 0`, a cut below `1` and any `θ > 0` fail.
example : (LeafTree.leaf 4095 0).cornersOK = false := by decide +kernel
example : (LeafTree.leaf 4096 (1 / 1024)).cornersOK = false := by decide +kernel
example : (LeafTree.node (.leaf 4096 0) (.leaf 4096 (1 / 1024))).cornersOK = false := by
  decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.evZ_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.evZ_eq_sum

/--
info: 'D4Packing.Scalar.Dep.Root.eval_Edep_pkg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.eval_Edep_pkg

/--
info: 'D4Packing.Scalar.Dep.Root.support_sum_list' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.support_sum_list

/--
info: 'D4Packing.Scalar.Dep.Root.degreeOf_Edep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.degreeOf_Edep

/--
info: 'D4Packing.Scalar.Dep.Root.bernsteinExpansion_E0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.bernsteinExpansion_E0

/--
info: 'D4Packing.Scalar.Dep.Root.rep_E0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rep_E0

/--
info: 'D4Packing.Scalar.Dep.Root.rep_mStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rep_mStep

/--
info: 'D4Packing.Scalar.Dep.Root.rep_mWalk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rep_mWalk

/--
info: 'D4Packing.Scalar.Dep.Root.rep_mLeaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.rep_mLeaf

/--
info: 'D4Packing.Scalar.Dep.Root.sum_pi_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.sum_pi_three

/--
info: 'D4Packing.Scalar.Dep.Root.eval_bernsteinPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.eval_bernsteinPolynomial

/--
info: 'D4Packing.Scalar.Dep.Root.eval_bernsteinExpansion_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.eval_bernsteinExpansion_cols

/--
info: 'D4Packing.Scalar.Dep.Root.cut_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.cut_anti

/--
info: 'D4Packing.Scalar.Dep.Root.theta_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.theta_mono

/--
info: 'D4Packing.Scalar.Dep.Root.vdep_nonneg_of_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.vdep_nonneg_of_box

/--
info: 'D4Packing.Scalar.Dep.Root.vdep_nonneg_of_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.vdep_nonneg_of_leaf

/--
info: 'D4Packing.Scalar.Dep.Root.inBox_stepBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.inBox_stepBox

/--
info: 'D4Packing.Scalar.Dep.Root.LeafTree.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.LeafTree.cover

/--
info: 'D4Packing.Scalar.Dep.Root.vPos_of_tree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.vPos_of_tree

/--
info: 'D4Packing.Scalar.Dep.Root.leafSound_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leafSound_of_blocks
