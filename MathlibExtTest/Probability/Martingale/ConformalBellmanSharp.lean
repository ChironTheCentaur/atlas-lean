/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.ConformalBellmanSharp

/-! Tests for `MathlibExt.Probability.Martingale.ConformalBellmanSharp`. -/

set_option autoImplicit false

namespace MathlibExtTest.ConformalBellmanSharp

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Probability.Martingale.ConformalBellmanSharp

/-- `‖B‖₅ ≤ 6.18`. -/
example : beurlingNorm 5 ≤ 309 / 50 :=
  beurlingNorm_le_of_isBound (by norm_num) isBound_five_sharp

/-- `‖B‖₆ ≤ 7.60`. -/
example : beurlingNorm 6 ≤ 38 / 5 :=
  beurlingNorm_le_of_isBound (by norm_num) isBound_six_sharp

/--
info: 'MathlibExt.Probability.Martingale.ConformalBellmanSharp.isBound_five_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.ConformalBellmanSharp.isBound_five_sharp

/--
info: 'MathlibExt.Probability.Martingale.ConformalBellmanSharp.isBound_six_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.ConformalBellmanSharp.isBound_six_sharp

end MathlibExtTest.ConformalBellmanSharp
