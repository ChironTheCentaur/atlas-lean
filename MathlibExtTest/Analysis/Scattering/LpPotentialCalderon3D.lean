/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LpPotentialCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.contDiff_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.contDiff_moll

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.hasCompactSupport_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.hasCompactSupport_moll

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.moll_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.moll_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_eq_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_eq_real

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.enorm_mollify_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.enorm_mollify_le

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.lintegral_enorm_bump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.lintegral_enorm_bump

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.continuous_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.continuous_mollify

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.eLpNorm_mollify_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.eLpNorm_mollify_le

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.support_moll_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.support_moll_subset

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_mollify

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_eLpNorm_mollify_sub_of_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_eLpNorm_mollify_sub_of_continuous

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_sub

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_eLpNorm_mollify_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_eLpNorm_mollify_sub

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.memLp_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.memLp_mollify

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.norm_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.norm_integral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integrable_mul_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integrable_mul_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_integral_mollify_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.tendsto_integral_mollify_mul

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.exteriorDataSubset_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.exteriorDataSubset_self

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.memLp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.laplacian

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.memLp_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.memLp_indicator

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.exists_closedBall_of_hasCompactSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.exists_closedBall_of_hasCompactSupport

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.eq_indicator_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.eq_indicator_mul

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.integrable_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.integrable_mul

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.integrable_mul_pot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.integrable_mul_pot

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_eq_zero_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_eq_zero_of_support

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.hasCompactSupport_of_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.hasCompactSupport_of_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.alessW_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.alessW_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.alessF_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.alessF_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.memLp_alessW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.memLp_alessW

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.memLp_alessF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.memLp_alessF

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.integrable_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.integrable_sol

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_alessW_mul_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_alessW_mul_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.mollify_apply

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.isTest_moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.isTest_moll_sub

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.isTest_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.isTest_mollify

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.neg_laplacian_mollify_alessW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.neg_laplacian_mollify_alessW

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_sub_mul_mul_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_sub_mul_mul_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_mul_fderiv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_mul_fderiv_eq

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.contDiff_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.contDiff_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_mul_laplacian_eq'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_mul_laplacian_eq'

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.contDiff_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.contDiff_two

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.continuous_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.continuous_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.continuous_transOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.continuous_transOp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.hasCompactSupport_transOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest.hasCompactSupport_transOp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_conv_mul_transOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_conv_mul_transOp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.norm_integral_Lp_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.norm_integral_Lp_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_resolvent_mul_transOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_resolvent_mul_transOp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_transOp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.integral_transOp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.locL6_of_memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.locL6_of_memLp

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.locL6_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.locL6_const

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.mul_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.LocL6.mul_continuous

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.locL6_cgoU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.locL6_cgoU

/--
info: 'MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.isVWSol_cgoU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.isVWSol_cgoU
