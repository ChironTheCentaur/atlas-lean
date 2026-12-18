/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.Deficit

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.Deficit`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CapLemma.gram_expand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.gram_expand

/--
info:
'D4Packing.CapLemma.J_ge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.J_ge

/--
info:
'D4Packing.CapLemma.five_deficit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.five_deficit

/--
info:
'D4Packing.CapLemma.card_five_containing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.card_five_containing

/--
info:
'D4Packing.CapLemma.avg_deficit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.avg_deficit
