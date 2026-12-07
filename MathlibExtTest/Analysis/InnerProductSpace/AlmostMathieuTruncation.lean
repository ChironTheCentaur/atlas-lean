/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTruncation

set_option autoImplicit false

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.truncCLM_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncCLM_mul_self

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isSelfAdjoint_truncCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSelfAdjoint_truncCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.tendsto_truncCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_truncCLM_apply

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isSelfAdjoint_truncAlmostMathieuCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSelfAdjoint_truncAlmostMathieuCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.norm_truncAlmostMathieuCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_truncAlmostMathieuCLM_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.tendsto_truncAlmostMathieuCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_truncAlmostMathieuCLM_apply

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.truncAlmostMathieuCLM_eq_almostMathieuCLM_of_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncAlmostMathieuCLM_eq_almostMathieuCLM_of_interior
