/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxC2Dense3D

open MathlibExt.Analysis.Scattering.BoxC2Dense3D

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.inner_jet4_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_jet4_right

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.inner_ibpTestVec_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_ibpTestVec_right

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.integrable_cmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cmp

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.inner_embH1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inner_embH1_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.inner_ibpTestLp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_ibpTestLp_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.weak_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms weak_identity

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.inner_b3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inner_b3

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.gradVec_eq_fderiv_b3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_eq_fderiv_b3

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.volume_coord_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms volume_coord_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.isOpen_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_openCube

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.mem_boxSetND_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_boxSetND_iff

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.openCube_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms openCube_subset

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.ae_mem_openCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ae_mem_openCube

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.mem_closedBox3_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_closedBox3_coord

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.fderiv_apply_eq_zero_of_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_eq_zero_of_const

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cut_rIn_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cut_rIn_pos

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cut_rIn_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cut_rIn_lt

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cutBump_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutBump_face

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cutBump_eventually_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutBump_eventually_one

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_cutX' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cutX

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cutX_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutX_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cutX_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutX_le_one

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cutX_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cutX_line

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.gradVec_cutX_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_cutX_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cutX_eventually_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutX_eventually_one

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.continuous_gradVec_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_gradVec_coord

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.weak_identity_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_identity_ext

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sep

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.gradVec_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_sep

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.sep_update_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sep_update_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.sep_update_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sep_update_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.abs_sep_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_sep_le_one

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.hasDerivAt_cfac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cfac

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.hasDerivAt_sfac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sfac

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_cfac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cfac

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_sfac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sfac

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_update_fac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_update_fac

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_cosK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cosK

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.contDiff_sinK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sinK

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.gradVec_cosK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_cosK

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.gradVec_sinK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gradVec_sinK

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.abs_cosK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_cosK_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.abs_sinK_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms abs_sinK_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.sinK_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sinK_face

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.integrable_mul_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_bdd

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.integrable_mul_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_continuous

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.integral_cmp_cosK_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_cmp_cosK_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cosK_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cosK_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.arg_add_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms arg_add_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.trig8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms trig8

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cK_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cK_mul

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cK_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cK_mem

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.one_mem_cosSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms one_mem_cosSpan

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.mul_mem_cosSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_mem_cosSpan

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cosK_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cosK_single

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cosAlg_separatesPoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosAlg_separatesPoints

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.cosAlg_dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cosAlg_dense

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.eq_zero_of_abs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_abs_le

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.integral_mul_continuous_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_continuous_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.ae_zero_of_integral_mul_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_zero_of_integral_mul_continuous

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.vanishes_of_tsupport_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishes_of_tsupport_subset

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.ae_grad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ae_grad_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.boxC2Dense' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms boxC2Dense

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.habermanBoxAlessandriniZero_of_equalDtN_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanBoxAlessandriniZero_of_equalDtN_uncond

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.habermanBoxAlessandriniZero_integral_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanBoxAlessandriniZero_integral_uncond

/--
info: 'MathlibExt.Analysis.Scattering.BoxC2Dense3D.weak_alessandrini_zero_of_harmonic_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_alessandrini_zero_of_harmonic_uncond
