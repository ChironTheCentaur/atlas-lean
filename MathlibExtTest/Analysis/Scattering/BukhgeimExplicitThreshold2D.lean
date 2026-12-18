/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D

/-!
# 2D Bukhgeim explicit threshold: API checks

Every declaration of `BukhgeimExplicitThreshold2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_le_one

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_of_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_of_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_of_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_of_one_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_le_self_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.clamp01_le_self_of_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.abs_clamp01_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.abs_clamp01_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_le_one

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_of_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_of_ge

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.radCut_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.abs_radCut_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.abs_radCut_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.farFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.farFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.farFun_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.farFun_of_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_le_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_le_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_le_of_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_farFun_le_of_inner

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.dist_farFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.dist_farFun_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.continuous_farFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.continuous_farFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.continuous_radCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.continuous_radCut

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.nearKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.nearKer

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.conjCauchyKernel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.conjCauchyKernel_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.conjCauchyKernel_eq'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.conjCauchyKernel_eq'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.measurable_nearKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.measurable_nearKer

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.isSchurKernel_nearKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.isSchurKernel_nearKer

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.uFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.uFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.integrable_farFun_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.integrable_farFun_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_uFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_uFun_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_uFun_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_uFun_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.continuous_uFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.continuous_uFun

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.collarCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.collarCut

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.abs_collarCut_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.abs_collarCut_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.collarCut_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.collarCut_of_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.collarCut_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.collarCut_of_ge

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.lipschitzWith_collarCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.lipschitzWith_collarCut

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_collarCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_collarCut_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_collarCut_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_collarCut_le'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_one_sub_collarCut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_one_sub_collarCut_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.tsupport_collarCut_mul_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.tsupport_collarCut_mul_subset

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_twistedDbarInv_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_twistedDbarInv_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.decayConst_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.decayConst_mono

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.decayConst_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.decayConst_div

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_oneLp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_oneLp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_twistedDbarInv_dInv_le_of_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_twistedDbarInv_dInv_le_of_scale

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.thresholdConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.thresholdConst

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.thresholdConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.thresholdConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_twistedDbarInv_comp_dInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_twistedDbarInv_comp_dInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.cgoThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.cgoThreshold

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.one_le_cgoThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.one_le_cgoThreshold

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_cgoOp_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.norm_cgoOp_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.integral_norm_sq_le_of_pairing_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D.integral_norm_sq_le_of_pairing_explicit
