/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.FromChecks

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.FromChecks`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.roundCover_c26'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.roundCover_c26

/--
info:
'D4Packing.Bridge.roundCover_c18'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.roundCover_c18

/--
info:
'D4Packing.Bridge.lemC26_of_checks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lemC26_of_checks

/--
info:
'D4Packing.Bridge.thm_bridge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.thm_bridge

/--
info:
'D4Packing.Bridge.thm_bridge_at_one_C_checks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.thm_bridge_at_one_C_checks
