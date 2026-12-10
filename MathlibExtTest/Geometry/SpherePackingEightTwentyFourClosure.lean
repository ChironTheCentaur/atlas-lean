/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingEightTwentyFourClosure

/-!
# Sphere packing in dimensions 8 and 24: API checks

The AIM statement unfolded against the Kepler-file definitions, and an axiom audit of the
closing theorem.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingEightTwentyFourClosure

open MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted
open MathlibExt.Geometry.KeplerConjectureWanted.Geometry.KeplerConjectureProblem

/-- The Wanted statement, unfolded: the optimal densities in dimensions 8 and 24. -/
example : Δ 8 = Real.pi ^ 4 / 384 ∧ Δ 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  spherePackingDensityEightTwentyFour_holds

example : spherePackingDensityEightTwentyFour := spherePackingDensityEightTwentyFour_holds

/--
info: 'MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted.spherePackingDensityEightTwentyFour_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms spherePackingDensityEightTwentyFour_holds

end MathlibExtTest.Geometry.SpherePackingEightTwentyFourClosure
