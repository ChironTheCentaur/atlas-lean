/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Root.RootMain

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Root.RootMain`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.KernelPSD.Lk_eq_Hk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.Lk_eq_Hk

/--
info:
'D4Packing.KernelPSD.diag_conjTranspose_mul_self_re_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.diag_conjTranspose_mul_self_re_nonneg

/--
info:
'D4Packing.KernelPSD.l_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.l_sq

/--
info:
'D4Packing.KernelPSD.kernel_entry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.kernel_entry

/--
info:
'D4Packing.KernelPSD.root'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.root
