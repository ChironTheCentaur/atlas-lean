/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Gap

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Gap`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Rigidity.lam2_zero'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.lam2_zero

/--
info:
'D4Packing.Rigidity.lam2_ge'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.lam2_ge

/--
info:
'D4Packing.Rigidity.sum_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.sum_two

/--
info:
'D4Packing.Rigidity.coef_radial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.coef_radial

/--
info:
'D4Packing.Rigidity.coef_rot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.coef_rot

/--
info:
'D4Packing.Rigidity.gap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.gap
