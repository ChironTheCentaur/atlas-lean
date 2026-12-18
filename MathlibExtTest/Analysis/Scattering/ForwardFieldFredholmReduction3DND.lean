/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

/-!
# Axiom-Hygiene Tests for `ForwardFieldFredholmReduction3DND`

Verifies that every theorem of the forward-field Fredholm reduction module (DT closure link 1, rung R1)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ForwardFieldFredholmReduction3DND

open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.contrastL2_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastL2_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.norm_contrastL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.memLp_mulFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mulFun

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.mulOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.memLp_indicator_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_indicator_L2

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.extFun_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extFun_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.extFun_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extFun_mem

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.norm_extFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_extFun

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.extOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.extOp_coeFn_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extOp_coeFn_restrict

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.oneLInf_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneLInf_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.potOp_coeFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms potOp_coeFn

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.helmholtzVolumeBilin_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeBilin_eq_comp

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.aestronglyMeasurable_fwdKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_fwdKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.memLp_fwdKernelFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_fwdKernelFun

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.mulOp_comp_potOp_eq_hsOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_comp_potOp_eq_hsOp

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.isCompactOperator_mulOp_comp_potOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_mulOp_comp_potOp

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.isUnit_one_sub_helmholtzVolumeBilin_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtzVolumeBilin_iff

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.isUnit_or_exists_resonanceState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_or_exists_resonanceState

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.isUnit_one_sub_helmholtz3DSystem_G_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub_helmholtz3DSystem_G_iff

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.isUnit_scaled_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_scaled_iff

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.eventually_not_mem_contrastResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_not_mem_contrastResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.isClosed_contrastResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_contrastResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.finite_contrastResonanceSet_inter_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_contrastResonanceSet_inter_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.countable_contrastResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_contrastResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND.zero_not_mem_contrastResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_not_mem_contrastResonanceSet

end MathlibExtTest.Analysis.Scattering.ForwardFieldFredholmReduction3DND
