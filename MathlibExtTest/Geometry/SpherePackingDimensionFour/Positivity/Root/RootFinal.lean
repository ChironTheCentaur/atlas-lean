/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Root.RootFinal

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Positivity.Root.RootFinal`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.KernelPSD.Hk_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.Hk_eq

/--
info:
'D4Packing.KernelPSD.rootPSD'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.KernelPSD.rootPSD
