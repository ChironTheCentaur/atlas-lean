/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.PsiLambdaPart

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.PsiLambdaPart`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Scalar.inv_sq_hasSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.inv_sq_hasSum

/--
info:
'D4Packing.Scalar.integrand_diff_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.integrand_diff_ge

/--
info:
'D4Packing.Scalar.Iq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Iq_eq

/--
info:
'D4Packing.Scalar.int_diff_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.int_diff_pow

/--
info:
'D4Packing.Scalar.omg_diff_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.omg_diff_ge

/--
info:
'D4Packing.Scalar.alpha_cast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.alpha_cast

/--
info:
'D4Packing.Scalar.omg_sum_flip'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.omg_sum_flip
