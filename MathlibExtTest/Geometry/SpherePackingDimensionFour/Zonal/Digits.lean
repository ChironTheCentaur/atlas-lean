/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Zonal.Digits

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Zonal.Digits`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Zonal.digit_lt'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.digit_lt

/--
info:
'D4Packing.Zonal.div_add'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.div_add

/--
info:
'D4Packing.Zonal.digit_add'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.digit_add

/--
info:
'D4Packing.Zonal.power_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.power_add

/--
info:
'D4Packing.Zonal.ev_nil'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.ev_nil

/--
info:
'D4Packing.Zonal.ev_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.ev_cons

/--
info:
'D4Packing.Zonal.ev_append'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.ev_append

/--
info:
'D4Packing.Zonal.pow0'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.pow0

/--
info:
'D4Packing.Zonal.ev_shift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.ev_shift

/--
info:
'D4Packing.Zonal.ev_relation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.ev_relation
