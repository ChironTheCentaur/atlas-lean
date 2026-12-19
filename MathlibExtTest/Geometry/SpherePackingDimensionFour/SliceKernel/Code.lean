/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Code

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Code`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.SliceKernel.sum_out'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.sum_out

/--
info:
'D4Packing.SliceKernel.kern_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.kern_pos

/--
info:
'D4Packing.SliceKernel.mem_subs2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.mem_subs2

/--
info:
'D4Packing.SliceKernel.mem_subs4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.mem_subs4

/--
info:
'D4Packing.SliceKernel.ofFinset_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.ofFinset_empty

/--
info:
'D4Packing.SliceKernel.A2_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.A2_eq

/--
info:
'D4Packing.SliceKernel.sum_subs2_eq_sum_A2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.sum_subs2_eq_sum_A2

/--
info:
'D4Packing.SliceKernel.A2_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.A2_empty

/--
info:
'D4Packing.SliceKernel.prop_slices_vcert_level2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.prop_slices_vcert_level2
