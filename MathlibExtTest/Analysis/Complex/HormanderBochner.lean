/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HormanderBochner

/-!
# Tests for `MathlibExt.Analysis.Complex.HormanderBochner`
-/

open MathlibExt.Analysis.Complex.HormanderBochner

/--
info: 'MathlibExt.Analysis.Complex.HormanderBochner.dbarAdj_wirtingerZBar_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dbarAdj_wirtingerZBar_comm

/--
info: 'MathlibExt.Analysis.Complex.HormanderBochner.differentiableAt_complex_of_wirtingerZBar_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_complex_of_wirtingerZBar_eq_zero

/--
info: 'MathlibExt.Analysis.Complex.HormanderBochner.bochner_kodaira_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bochner_kodaira_identity

/--
info: 'MathlibExt.Analysis.Complex.HormanderBochner.bochner_kodaira_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bochner_kodaira_inequality
