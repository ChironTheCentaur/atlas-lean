/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.RootLeaf0Path

set_option autoImplicit false

set_option Elab.async false

open D4Packing.Scalar.Dep.Root

-- Negative control, on the real data: halvings 6 to 10 with the first direction flipped do not
-- reach the checkpoint.
example : walkP 5 [false, false, true, true, true] midLit5 ≠ midLit10 := by decide +kernel

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_seg1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_seg1

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_seg2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_seg2

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_seg3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_seg3

/--
info: 'D4Packing.Scalar.Dep.Root.leaf0_path' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms D4Packing.Scalar.Dep.Root.leaf0_path
