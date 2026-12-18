/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.Constraint

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.Cap.Constraint`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.CapLemma.lmin_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.lmin_le

/--
info:
'D4Packing.CapLemma.half_cast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.half_cast

/--
info:
'D4Packing.CapLemma.norm_sq_le_gram'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.norm_sq_le_gram

/--
info:
'D4Packing.CapLemma.feas_of_vectors'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CapLemma.feas_of_vectors
