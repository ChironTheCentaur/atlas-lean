/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Ineq25PolyEBound

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.WeightedFlags.Ineq25PolyEBound`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Scalar.Sp_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Sp_mul

/--
info:
'D4Packing.Scalar.Sr_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Sr_nonneg

/--
info:
'D4Packing.Scalar.Sr_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Sr_zero

/--
info:
'D4Packing.Scalar.KR_Rc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.KR_Rc

/--
info:
'D4Packing.Scalar.pC_eq'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.pC_eq

/--
info:
'D4Packing.Scalar.Cp_len'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Cp_len

/--
info:
'D4Packing.Scalar.Sc_div'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Sc_div

/--
info:
'D4Packing.Scalar.ev_Cp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.ev_Cp

/--
info:
'D4Packing.Scalar.eps1_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.eps1_ge

/--
info:
'D4Packing.Scalar.split4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.split4

/--
info:
'D4Packing.Scalar.Edep_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Scalar.Edep_le
