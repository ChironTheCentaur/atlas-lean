/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.ConformalBellmanGeneral

/-! Tests for `MathlibExt.Probability.Martingale.ConformalBellmanGeneral`. -/

set_option autoImplicit false

namespace MathlibExtTest.ConformalBellmanGeneral

/--
info: 'MathlibExt.Probability.Martingale.ConformalBellmanGeneral.smoothForm_nonpos_of_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Probability.Martingale.ConformalBellmanGeneral.smoothForm_nonpos_of_dual

/--
info: 'MathlibExt.Probability.Martingale.ConformalBellmanGeneral.ConformalBellman.isBound_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Probability.Martingale.ConformalBellmanGeneral.ConformalBellman.isBound_two_mul

end MathlibExtTest.ConformalBellmanGeneral
