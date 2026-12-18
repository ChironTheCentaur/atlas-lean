/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Phi

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Phi`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Scalar.hasSum_succ_mul_geom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.hasSum_succ_mul_geom

/--
info:
'D4Packing.Scalar.omg_pointwise'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.omg_pointwise

/--
info:
'D4Packing.Scalar.omgTerm_cont'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.omgTerm_cont

/--
info:
'D4Packing.Scalar.omgTerm_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.omgTerm_nonneg

/--
info:
'D4Packing.Scalar.integral_omgTerm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.integral_omgTerm

/--
info:
'D4Packing.Scalar.hasSum_omg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.hasSum_omg

/--
info:
'D4Packing.Scalar.choose_eq_cR'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.choose_eq_cR

/--
info:
'D4Packing.Scalar.hasSum_tht'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.hasSum_tht
