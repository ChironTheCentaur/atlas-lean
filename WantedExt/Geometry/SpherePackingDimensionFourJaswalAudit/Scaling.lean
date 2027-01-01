/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Geometry.SpherePackingDimensionFourJaswal.Scaling

-- Moved from MathlibExtTest (which may not import WantedExt); keep that library's options.
set_option linter.mathlibStandardSet false
set_option pp.mvars.anonymous false

/-! Axiom audit of
`WantedExt.Geometry.SpherePackingDimensionFourJaswal.Scaling`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_balls'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_balls

/--
info:
'WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_finiteDensity'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_finiteDensity

/--
info:
'WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_finiteDensity''
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_finiteDensity'

/--
info:
'WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_density'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WantedExt.Geometry.SpherePackingDimensionFourJaswal.SpherePacking.scale_density
