/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Zonal.Transfer

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Zonal.Transfer`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Zonal.claim_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.claim_zero

/--
info:
'D4Packing.Zonal.idx_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.idx_le

/--
info:
'D4Packing.Zonal.idx_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.idx_sub

/--
info:
'D4Packing.Zonal.one_move'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.one_move

/--
info:
'D4Packing.Zonal.transfer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.transfer

/--
info:
'D4Packing.Zonal.all_moves_small'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.all_moves_small
