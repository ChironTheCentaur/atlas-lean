/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Final

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Final`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Radial.matZonalPSD'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.matZonalPSD

/--
info:
'D4Packing.Radial.Closed.thm_radial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Closed.thm_radial

/--
info:
'D4Packing.Radial.Closed.prop_level'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Closed.prop_level
