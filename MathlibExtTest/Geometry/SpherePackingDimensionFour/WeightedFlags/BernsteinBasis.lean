/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.BernsteinBasis

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.BernsteinBasis`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Scalar.Dep.bin_choose'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.bin_choose

/--
info:
'D4Packing.Scalar.Dep.coef_change'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.coef_change

/--
info:
'D4Packing.Scalar.Dep.change_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Dep.change_eval
