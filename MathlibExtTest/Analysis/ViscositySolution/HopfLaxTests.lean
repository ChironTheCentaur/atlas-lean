/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.ViscositySolution.ComparisonHopfLaxWanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.ViscositySolution.HopfLaxTests

open MathlibExt.Analysis.ViscositySolutionWanted

/--
info: 'MathlibExt.Analysis.ViscositySolutionWanted.hopfLax_isViscositySolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hopfLax_isViscositySolution

end MathlibExtTest.Analysis.ViscositySolution.HopfLaxTests
