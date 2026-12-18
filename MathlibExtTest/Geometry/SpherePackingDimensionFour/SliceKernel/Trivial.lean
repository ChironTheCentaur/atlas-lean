/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Trivial

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Trivial`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.SliceKernel.psi_trivial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.psi_trivial

/--
info:
'D4Packing.SliceKernel.hermRe_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.hermRe_const

/--
info:
'D4Packing.SliceKernel.psi0_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.psi0_kap

/--
info:
'D4Packing.SliceKernel.Z_trivial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.Z_trivial

/--
info:
'D4Packing.SliceKernel.Z_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SliceKernel.Z_empty
