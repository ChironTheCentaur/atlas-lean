/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Main

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Main`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Reduction.contract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.contract

/--
info:
'D4Packing.Reduction.lem_contract_proved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.lem_contract_proved

/--
info:
'D4Packing.Reduction.lem_radialcap_proved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.lem_radialcap_proved

/--
info:
'D4Packing.Reduction.propNear_of_checks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.propNear_of_checks

/--
info:
'D4Packing.Reduction.propMixed_of_checks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.propMixed_of_checks

/--
info:
'D4Packing.Reduction.prop33_of_checks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Reduction.prop33_of_checks
