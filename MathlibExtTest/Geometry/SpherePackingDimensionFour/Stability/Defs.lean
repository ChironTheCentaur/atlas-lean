/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Defs

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Defs`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.psum_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.psum_mono

/--
info:
'D4Packing.Bridge.psum_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.psum_add

/--
info:
'D4Packing.Bridge.psum_const_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.psum_const_mul

/--
info:
'D4Packing.Bridge.psum_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.psum_sub

/--
info:
'D4Packing.Bridge.psum_finset_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.psum_finset_sum

/--
info:
'D4Packing.Bridge.sum_sum_eq_two_psum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.sum_sum_eq_two_psum

/--
info:
'D4Packing.Bridge.psum_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.psum_const

/--
info:
'D4Packing.Bridge.inner_self_of_unit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.inner_self_of_unit

/--
info:
'D4Packing.Bridge.neg_one_le_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.neg_one_le_inner

/--
info:
'D4Packing.Bridge.err_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.err_nonneg

/--
info:
'D4Packing.Bridge.tsig_le_err'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.tsig_le_err

/--
info:
'D4Packing.Bridge.tsig_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.tsig_nonneg

/--
info:
'D4Packing.Bridge.labDistSq_le_tsig'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.labDistSq_le_tsig

/--
info:
'D4Packing.Bridge.labDistSq_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.labDistSq_nonneg

/--
info:
'D4Packing.Bridge.labDist_le_of_err'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.labDist_le_of_err

/--
info:
'D4Packing.Bridge.Far.tsig_gt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.Far.tsig_gt
