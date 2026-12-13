/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.EulerLagrange

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Calculus.EulerLagrangeTests

open MathlibExt.Analysis.EulerLagrangeWanted.Analysis

/--
info: 'MathlibExt.Analysis.EulerLagrangeWanted.Analysis.euler_lagrange_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euler_lagrange_equation

end MathlibExtTest.Analysis.Calculus.EulerLagrangeTests
