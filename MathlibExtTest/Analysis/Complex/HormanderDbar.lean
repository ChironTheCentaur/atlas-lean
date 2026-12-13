/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HormanderDbar

/-!
# Tests for `MathlibExt.Analysis.Complex.HormanderDbar`
-/

open MathlibExt.Analysis.Complex.HormanderDbar

/--
info: 'MathlibExt.Analysis.Complex.HormanderDbar.integral_levi_le_norm_sq_of_weakDbarKernel_weakDbarAdj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_levi_le_norm_sq_of_weakDbarKernel_weakDbarAdj

/--
info: 'MathlibExt.Analysis.Complex.HormanderDbar.exists_holomorphic_sub_l2_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_holomorphic_sub_l2_bound
