/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.DanzerGrunbaum
import WantedExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted

set_option autoImplicit false

namespace MathlibExtTest.Geometry.DanzerGrunbaum

open MathlibExt.Geometry.DanzerGrunbaum
open MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted

/--
info: 'MathlibExt.Geometry.DanzerGrunbaum.card_le_two_pow_of_nonneg_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_le_two_pow_of_nonneg_inner

/--
info: 'MathlibExt.Geometry.DanzerGrunbaum.obtuseAngle_of_card_eq_two_pow_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obtuseAngle_of_card_eq_two_pow_add_one

/--
info: 'MathlibExt.Geometry.ObtuseAngleAmongPointsErdosProblem224Wanted.obtuseAngleAmongTwoPowPlusOnePoints_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obtuseAngleAmongTwoPowPlusOnePoints_holds

end MathlibExtTest.Geometry.DanzerGrunbaum
