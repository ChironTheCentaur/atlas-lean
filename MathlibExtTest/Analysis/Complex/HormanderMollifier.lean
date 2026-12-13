/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HormanderMollifier

/-!
# Tests for `MathlibExt.Analysis.Complex.HormanderMollifier`
-/

open MathlibExt.Analysis.Complex.HormanderMollifier

/--
info: 'MathlibExt.Analysis.Complex.HormanderMollifier.memLp_mollify_and_integral_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mollify_and_integral_sq_le

/--
info: 'MathlibExt.Analysis.Complex.HormanderMollifier.tendsto_integral_norm_sq_mollify_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_norm_sq_mollify_sub

/--
info: 'MathlibExt.Analysis.Complex.HormanderMollifier.norm_sq_le_div_volume_closedBall_integral_sq_of_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_le_div_volume_closedBall_integral_sq_of_differentiable

/--
info: 'MathlibExt.Analysis.Complex.HormanderMollifier.weyl_lemma_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyl_lemma_dbar
