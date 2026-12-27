/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestTree

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestTree

open D4Packing.Scalar.Dep

-- A leaf box whose single coefficient is nonnegative: the tree `leaf` passes and `boxesC`
-- returns one leaf at depth `0`.
example : boxesC 0 0 1 [[1]] 0 0 0 1 1 = some (1, 0) :=
  BoxTree.boxesC_eq_some .leaf 1 [[1]] 0 0 0 1 1 ⟨rfl, by decide +kernel⟩ (by decide)

/--
info: 'D4Packing.Scalar.Dep.BoxTree.boxesC_eq_some' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BoxTree.boxesC_eq_some

/--
info: 'D4Packing.Scalar.Dep.BoxTree.isSome_boxesC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms BoxTree.isSome_boxesC

/--
info: 'D4Packing.Scalar.Dep.ineq25Test_of_passes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ineq25Test_of_passes

/--
info: 'D4Packing.Scalar.Dep.ineq25Check_of_passes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ineq25Check_of_passes

end MathlibExtTest.Geometry.SpherePackingDimensionFour.WeightedFlags.IntegralTestTree
