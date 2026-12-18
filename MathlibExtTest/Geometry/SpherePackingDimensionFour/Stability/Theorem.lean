/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Theorem

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Stability.Theorem`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Bridge.boxRaw_en'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.boxRaw_en

/--
info:
'D4Packing.Bridge.gap_cast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.gap_cast

/--
info:
'D4Packing.Bridge.line18_gap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.line18_gap

/--
info:
'D4Packing.Bridge.band_gap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.band_gap

/--
info:
'D4Packing.Bridge.thm_bridge_of_lemC26'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.thm_bridge_of_lemC26

/--
info:
'D4Packing.Bridge.lem_halfframe_proved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lem_halfframe_proved

/--
info:
'D4Packing.Bridge.lem_halfframe_lim_proved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Bridge.lem_halfframe_lim_proved
