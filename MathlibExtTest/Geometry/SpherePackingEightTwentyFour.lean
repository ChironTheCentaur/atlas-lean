/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingEightTwentyFour

namespace MathlibExtTest.Geometry.SpherePackingEightTwentyFour

open MathlibExt.Geometry.CohnElkiesBound
open MathlibExt.Geometry.SpherePackingEightTwentyFour

example : optimalPackingDensity 8 = Real.pi ^ 4 / 384 :=
  optimalPackingDensity_eight

example : optimalPackingDensity 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  optimalPackingDensity_twentyFour

example :
    optimalPackingDensity 8 = Real.pi ^ 4 / 384 ∧
      optimalPackingDensity 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  spherePackingDensity_eight_and_twentyFour

/--
info: 'MathlibExt.Geometry.SpherePackingEightTwentyFour.optimalPackingDensity_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optimalPackingDensity_eight

/--
info: 'MathlibExt.Geometry.SpherePackingEightTwentyFour.optimalPackingDensity_twentyFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optimalPackingDensity_twentyFour

/--
info: 'MathlibExt.Geometry.SpherePackingEightTwentyFour.spherePackingDensity_eight_and_twentyFour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spherePackingDensity_eight_and_twentyFour

end MathlibExtTest.Geometry.SpherePackingEightTwentyFour
