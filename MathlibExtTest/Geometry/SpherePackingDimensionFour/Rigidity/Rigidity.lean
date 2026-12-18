/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Rigidity

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Rigidity`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Rigidity.dotL_nil_left'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotL_nil_left

/--
info:
'D4Packing.Rigidity.dotL_nil_right'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotL_nil_right

/--
info:
'D4Packing.Rigidity.dotL_cons'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotL_cons

/--
info:
'D4Packing.Rigidity.dotL_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotL_eq

/--
info:
'D4Packing.Rigidity.dotLL_nil_left'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotLL_nil_left

/--
info:
'D4Packing.Rigidity.dotLL_nil_right'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotLL_nil_right

/--
info:
'D4Packing.Rigidity.dotLL_cons'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotLL_cons

/--
info:
'D4Packing.Rigidity.dotLL_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dotLL_eq

/--
info:
'D4Packing.Rigidity.shape_get'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.shape_get

/--
info:
'D4Packing.Rigidity.B_gram'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.B_gram

/--
info:
'D4Packing.Rigidity.AB_gram'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.AB_gram

/--
info:
'D4Packing.Rigidity.AB_entry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.AB_entry

/--
info:
'D4Packing.Rigidity.mentry_eq'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.mentry_eq

/--
info:
'D4Packing.Rigidity.gl_eq'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.gl_eq

/--
info:
'D4Packing.Rigidity.lam2_values'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.lam2_values

/--
info:
'D4Packing.Rigidity.dz_pos'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dz_pos

/--
info:
'D4Packing.Rigidity.B_radial'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.B_radial

/--
info:
'D4Packing.Rigidity.B_rot'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.B_rot

/--
info:
'D4Packing.Rigidity.four_Mop_bV'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.four_Mop_bV

/--
info:
'D4Packing.Rigidity.Mop_expand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.Mop_expand

/--
info:
'D4Packing.Rigidity.expand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.expand

/--
info:
'D4Packing.Rigidity.sq_sum_expand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.sq_sum_expand

/--
info:
'D4Packing.Rigidity.dz_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.dz_ne

/--
info:
'D4Packing.Rigidity.expand_v'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.expand_v

/--
info:
'D4Packing.Rigidity.edgeSum_Mop_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.edgeSum_Mop_sq

/--
info:
'D4Packing.Rigidity.spectral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.spectral
