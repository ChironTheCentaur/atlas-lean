/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Basic

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Basic`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Radial.Uk_one_aux'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Uk_one_aux

/--
info:
'D4Packing.Radial.Uk_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Uk_one

/--
info:
'D4Packing.Radial.Zk_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Zk_one

/--
info:
'D4Packing.Radial.dot_mulVec_eq_qf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.dot_mulVec_eq_qf

/--
info:
'D4Packing.Radial.qf_add_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.qf_add_left

/--
info:
'D4Packing.Radial.qf_add_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.qf_add_right

/--
info:
'D4Packing.Radial.qf_sum_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.qf_sum_left

/--
info:
'D4Packing.Radial.qf_sum_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.qf_sum_right

/--
info:
'D4Packing.Radial.PosSemidef.symm_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.PosSemidef.symm_apply

/--
info:
'D4Packing.Radial.qf_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.qf_comm

/--
info:
'D4Packing.Radial.qf_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.qf_nonneg
