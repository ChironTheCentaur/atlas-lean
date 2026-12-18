/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Zonal.Main

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Zonal.Main`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.KernelPSD.trace_conjTranspose_mul_self_re_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.trace_conjTranspose_mul_self_re_nonneg

/--
info:
'D4Packing.KernelPSD.trace_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.trace_kernel

/--
info:
'D4Packing.KernelPSD.zonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.zonal
