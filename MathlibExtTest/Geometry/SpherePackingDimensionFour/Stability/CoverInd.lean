/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.CoverInd

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.CoverInd`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.inCell_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inCell_neg

/--
info:
'D4Packing.Bridge.inCell_sign'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inCell_sign

/--
info:
'D4Packing.Bridge.inCell_letter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inCell_letter

/--
info:
'D4Packing.Bridge.letter_cases'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.letter_cases

/--
info:
'D4Packing.Bridge.row0_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.row0_lt

/--
info:
'D4Packing.Bridge.row0_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.row0_zero

/--
info:
'D4Packing.Bridge.row0_cases'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.row0_cases

/--
info:
'D4Packing.Bridge.first_nonzero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.first_nonzero

/--
info:
'D4Packing.Bridge.row_exists'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.row_exists

/--
info:
'D4Packing.Bridge.extZ_lt_lt'
depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.extZ_lt_lt

/--
info:
'D4Packing.Bridge.extZ_lt_eq'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.extZ_lt_eq

/--
info:
'D4Packing.Bridge.extZ_eq_lt'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.extZ_eq_lt

/--
info:
'D4Packing.Bridge.extZ_eq_eq'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.extZ_eq_eq

/--
info:
'D4Packing.Bridge.pre_val'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.pre_val

/--
info:
'D4Packing.Bridge.pre_inj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.pre_inj

/--
info:
'D4Packing.Bridge.pre_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.pre_lt

/--
info:
'D4Packing.Bridge.lev_val'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lev_val

/--
info:
'D4Packing.Bridge.lev_inj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lev_inj

/--
info:
'D4Packing.Bridge.lev_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lev_lt

/--
info:
'D4Packing.Bridge.perm_lt'
depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.perm_lt

/--
info:
'D4Packing.Bridge.abs_pm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.abs_pm

/--
info:
'D4Packing.Bridge.subU_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.subU_norm

/--
info:
'D4Packing.Bridge.subU_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.subU_inner

/--
info:
'D4Packing.Bridge.subU_en'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.subU_en

/--
info:
'D4Packing.Bridge.block_phi_false'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.block_phi_false

/--
info:
'D4Packing.Bridge.block_lag_false'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.block_lag_false

/--
info:
'D4Packing.Bridge.cells_ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.cells_ext

/--
info:
'D4Packing.Bridge.cells_perm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.cells_perm

/--
info:
'D4Packing.Bridge.inv_step'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inv_step

/--
info:
'D4Packing.Bridge.inv_all'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inv_all

/--
info:
'D4Packing.Bridge.sg_decide'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.sg_decide

/--
info:
'D4Packing.Bridge.enS_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.enS_univ

/--
info:
'D4Packing.Bridge.cover_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.cover_sound
