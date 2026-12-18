/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pole

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pole`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Cases.norm_dir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.norm_dir

/--
info:
'D4Packing.Cases.kap_pole_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.kap_pole_pair

/--
info:
'D4Packing.Cases.kap_sR'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.kap_sR

/--
info:
'D4Packing.Cases.kap_pole_star'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.kap_pole_star

/--
info:
'D4Packing.Cases.lem_pole'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Cases.lem_pole
