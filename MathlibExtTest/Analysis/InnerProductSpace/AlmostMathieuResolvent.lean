/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuResolvent

/-!
# Tests for the resolvent of the almost Mathieu operator

Axiom checks for the resolvent identities, the joint continuity results, and the exact
self-adjoint resolvent norm in `MathlibExt.Analysis.InnerProductSpace.AlmostMathieuResolvent`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.resolvent_sub_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_sub_resolvent

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.resolvent_sub_resolvent_op' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_sub_resolvent_op

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.continuous_almostMathieuCLM_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_almostMathieuCLM_joint

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isOpen_setOf_mem_resolventSet_almostMathieuCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_setOf_mem_resolventSet_almostMathieuCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.continuousOn_resolvent_almostMathieuCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_resolvent_almostMathieuCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.norm_resolvent_eq_inv_sInf_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_resolvent_eq_inv_sInf_dist

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.norm_resolvent_almostMathieuCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_resolvent_almostMathieuCLM

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
