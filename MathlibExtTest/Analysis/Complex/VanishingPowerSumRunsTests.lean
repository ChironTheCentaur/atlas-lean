/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.VanishingPowerSumRunsErdosProblem974Wanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Complex.VanishingPowerSumRunsTests

/--
info: 'MathlibExt.Analysis.Complex.VanishingPowerSumRuns.vanishingPowerSumRunsConfiguration_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Complex.VanishingPowerSumRuns.vanishingPowerSumRunsConfiguration_holds

/--
info: 'MathlibExt.Analysis.VanishingPowerSumRunsErdosProblem974Wanted.vanishingPowerSumRunsConfiguration_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.VanishingPowerSumRunsErdosProblem974Wanted.vanishingPowerSumRunsConfiguration_holds

end MathlibExtTest.Analysis.Complex.VanishingPowerSumRunsTests
