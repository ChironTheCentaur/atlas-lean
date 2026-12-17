/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Density.CubeLattice

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Density.CubeLattice`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.PackingBounds.cubeBasis_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.cubeBasis_apply

/--
info:
'D4Packing.PackingBounds.cubeBasis_coord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.cubeBasis_coord

/--
info:
'D4Packing.PackingBounds.mem_cubeLat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.mem_cubeLat

/--
info:
'D4Packing.PackingBounds.volume_fd_basisFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.volume_fd_basisFun

/--
info:
'D4Packing.PackingBounds.covolume_cubeLat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.PackingBounds.covolume_cubeLat
