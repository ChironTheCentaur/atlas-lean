/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Zonal.Quat

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Zonal.Quat`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.KernelPSD.inner4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.inner4

/--
info:
'D4Packing.KernelPSD.norm4'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.norm4

/--
info:
'D4Packing.KernelPSD.A_herm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.A_herm

/--
info:
'D4Packing.KernelPSD.A_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.A_trace

/--
info:
'D4Packing.KernelPSD.A_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.A_det

/--
info:
'D4Packing.KernelPSD.A_det2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.A_det2
