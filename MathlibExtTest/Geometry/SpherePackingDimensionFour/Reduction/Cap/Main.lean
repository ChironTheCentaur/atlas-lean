/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.Main

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.Main`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CapLemma.gM_eq_fM_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.gM_eq_fM_neg

/--
info:
'D4Packing.CapLemma.sorted_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.sorted_bound

/--
info:
'D4Packing.CapLemma.lem_cap_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.lem_cap_of

/--
info:
'D4Packing.CapLemma.lem_cap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.lem_cap
