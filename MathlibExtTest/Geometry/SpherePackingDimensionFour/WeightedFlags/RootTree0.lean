/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootTree0

set_option autoImplicit false

open D4Packing.Scalar.Dep D4Packing.Scalar.Dep.Root

-- The leaf of `RootLeaf0` sits on the box `[127/128, 1] × [29/32, 29/32 + 1/256]`.
example : boxOf path0 = (127 / 128, 29 / 32, 1 / 256, 1 / 256) := by decide +kernel
example : cornerOK (boxOf path0) 3129 theta0 = true := by decide +kernel

-- Negative controls: its cut one unit lower, or its `θ` one grid step higher, fails the corner.
example : cornerOK (boxOf path0) 3128 theta0 = false := by decide +kernel
example : cornerOK (boxOf path0) 3129 (theta0 + 1 / 1024) = false := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.tree0_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.tree0_length

/--
info: 'D4Packing.Scalar.Dep.Root.tree0_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.tree0_corners

/--
info: 'D4Packing.Scalar.Dep.Root.tree0_mem_leaf0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.tree0_mem_leaf0

/--
info: 'D4Packing.Scalar.Dep.Root.tree0_leaf0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.tree0_leaf0

/--
info: 'D4Packing.Scalar.Dep.Root.vPos_of_tree0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.vPos_of_tree0
