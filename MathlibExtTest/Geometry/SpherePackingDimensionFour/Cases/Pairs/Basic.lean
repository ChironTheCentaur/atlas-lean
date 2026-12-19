/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Basic

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Basic`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CasePairs.norm_dir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.norm_dir

/--
info:
'D4Packing.CasePairs.solvable_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.solvable_mono

/--
info:
'D4Packing.CasePairs.ρ_gt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.ρ_gt

/--
info:
'D4Packing.CasePairs.ρ_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.ρ_lt

/--
info:
'D4Packing.CasePairs.ζ_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.ζ_lt

/--
info:
'D4Packing.CasePairs.K1_P'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.K1_P

/--
info:
'D4Packing.CasePairs.K1_anti'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.K1_anti

/--
info:
'D4Packing.CasePairs.K1_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.K1_le_one

/--
info:
'D4Packing.CasePairs.G_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.G_eq
