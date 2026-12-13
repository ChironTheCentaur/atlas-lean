/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.ODE.LinearizedInstabilityWanted

set_option autoImplicit false

namespace MathlibExtTest.Analysis.ODE.LinearizedInstabilityTests

open MathlibExt.Analysis.ODE.LinearizedInstabilityWanted

/--
info: 'MathlibExt.Analysis.ODE.LinearizedInstabilityWanted.exists_unstable_of_hasFDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unstable_of_hasFDerivAt

end MathlibExtTest.Analysis.ODE.LinearizedInstabilityTests
