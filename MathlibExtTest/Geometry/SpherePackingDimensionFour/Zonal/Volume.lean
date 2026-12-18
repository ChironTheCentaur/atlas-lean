/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Zonal.Volume

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Zonal.Volume`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Zonal.mix_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.mix_eq

/--
info:
'D4Packing.Zonal.vol_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.vol_kap

/--
info:
'D4Packing.Zonal.gram_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.gram_kap

/--
info:
'D4Packing.Zonal.Data.cross_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.Data.cross_id

/--
info:
'D4Packing.Zonal.vol_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Zonal.vol_sq
