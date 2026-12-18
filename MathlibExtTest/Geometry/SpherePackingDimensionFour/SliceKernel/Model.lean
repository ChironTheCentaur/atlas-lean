/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Model

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Model`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.SliceKernel.wt_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.wt_nonneg

/--
info:
'D4Packing.SliceKernel.hermRe_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.hermRe_split

/--
info:
'D4Packing.SliceKernel.sum4_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.sum4_comm

/--
info:
'D4Packing.SliceKernel.real_gram'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.real_gram

/--
info:
'D4Packing.SliceKernel.lin_out'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.lin_out

/--
info:
'D4Packing.SliceKernel.gram_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.gram_pos

/--
info:
'D4Packing.SliceKernel.level2_kernel_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.level2_kernel_pos

/--
info:
'D4Packing.SliceKernel.quad_of_psd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.quad_of_psd

/--
info:
'D4Packing.SliceKernel.level2_psd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.level2_psd
