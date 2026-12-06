/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Algebra.BarrettJohnsonConverseAIMLinearAlgebraProblem15Wanted

namespace MathlibExtTest.Algebra.BarrettJohnsonConverse

open MathlibExt.Algebra.BarrettJohnsonConverseAIMLinearAlgebraProblem15Wanted

example : barrettJohnsonConverse := barrettJohnsonConverse_holds

/--
info: 'MathlibExt.Algebra.BarrettJohnsonConverseAIMLinearAlgebraProblem15Wanted.barrettJohnsonConverse_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms barrettJohnsonConverse_holds

end MathlibExtTest.Algebra.BarrettJohnsonConverse
