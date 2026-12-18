/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.ThreePointForms

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.ThreePointForms`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Engine.eA_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Engine.eA_zero

/--
info:
'D4Packing.Engine.lem_root_a'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Engine.lem_root_a

/--
info:
'D4Packing.Engine.eB_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Engine.eB_zero

/--
info:
'D4Packing.Engine.lem_root_b'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Engine.lem_root_b
