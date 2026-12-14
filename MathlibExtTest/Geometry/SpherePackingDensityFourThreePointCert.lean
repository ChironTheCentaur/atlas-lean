/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFourThreePointCert

/-!
# Sharp four-dimensional sphere-packing three-point certificate: API and axiom checks

Verifies the headline theorem signatures (`threePointCert4_sharp`,
`spherePackingDensity4_le_threePoint`, `centerDensity4_le_threePoint`, and
`spherePackingDensity4_le_dLOV2014_via_threePoint`) and confirms they depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDensityFourThreePointCert

open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.ThreePointPackingBound
open MathlibExt.Geometry.SpherePackingDensityFourThreePointCert

noncomputable section

example : ThreePointCert4 ((13029 : ℝ) / 100000) := threePointCert4_sharp

example :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000)) :=
  spherePackingDensity4_le_threePoint

example : centerDensity4 ≤ ENNReal.ofReal ((13029 : ℝ) / 100000) :=
  centerDensity4_le_threePoint

example :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((130587 : ℝ) / 1000000)) :=
  spherePackingDensity4_le_dLOV2014_via_threePoint

/--
info: 'MathlibExt.Geometry.SpherePackingDensityFourThreePointCert.threePointCert4_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threePointCert4_sharp

/--
info: 'MathlibExt.Geometry.SpherePackingDensityFourThreePointCert.spherePackingDensity4_le_threePoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spherePackingDensity4_le_threePoint

/--
info: 'MathlibExt.Geometry.SpherePackingDensityFourThreePointCert.spherePackingDensity4_le_dLOV2014_via_threePoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spherePackingDensity4_le_dLOV2014_via_threePoint

end

end MathlibExtTest.Geometry.SpherePackingDensityFourThreePointCert
