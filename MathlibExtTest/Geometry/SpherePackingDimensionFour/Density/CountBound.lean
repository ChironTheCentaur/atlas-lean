/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Density.CountBound

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Density.CountBound`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.coord_le_dist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.coord_le_dist

/--
info:
'D4Packing.PackingBounds.lat_coord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.lat_coord

/--
info:
'D4Packing.PackingBounds.lat_big'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.lat_big

/--
info:
'D4Packing.PackingBounds.rep_unique'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.rep_unique

/--
info:
'D4Packing.PackingBounds.repeat_sep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.repeat_sep

/--
info:
'D4Packing.PackingBounds.Wcount_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.Wcount_le

/--
info:
'D4Packing.PackingBounds.count_bound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.count_bound
