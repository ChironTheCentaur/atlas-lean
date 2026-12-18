/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

/-!
# 2D limited-aperture uniqueness and stability: API checks

Every declaration of `LimitedAperture2DUniquenessAndStability` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleKernel

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_exp_le_exp_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_exp_le_exp_norm

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_cos_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_cos_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_sin_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_sin_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleExponent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleExponent_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDerivAt_circleKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDerivAt_circleKernel

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.continuous_circleKernel_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.continuous_circleKernel_inner

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleKernel_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleKernel_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_cos_le_exp_abs_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_cos_le_exp_abs_im

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_sin_le_exp_abs_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_sin_le_exp_abs_im

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleKernel_le_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleKernel_le_strip

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleFun

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleFun_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleFun_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.differentiable_circleFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.differentiable_circleFun

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleFun_add_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circleFun_add_two_pi

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleFun_le_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleFun_le_strip

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleFun_le_of_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circleFun_le_of_arc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circlePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circlePt

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circlePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_circlePt

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.exists_circlePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.exists_circlePt

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.dist_circlePt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.dist_circlePt_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circlePt_mem_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.circlePt_mem_arc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_mono

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.le_holderStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.le_holderStep

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_holderStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_holderStep

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.holderStep_zero

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExponent

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExponent_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExponent_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExponent_le_one

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.stripConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.stripConst

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.stripConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.stripConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.stripConst_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.stripConst_neg

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_integral_le_of_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_integral_le_of_arc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_exp_I_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_exp_I_mul

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity.nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity.nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity.mono

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity.sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.HasDensity.sub

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_le_of_arcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_le_of_arcs

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_rpow_two_rpow_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_rpow_two_rpow_half

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_le_of_ae_bound_volX'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_le_of_ae_bound_volX'

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_conj_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.lsFarField2D_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.lsFarField2D_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.obsWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.obsWeight

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_obsWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_obsWeight

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.continuous_obsWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.continuous_obsWeight

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.memLp_obsVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.memLp_obsVec

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.obsVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.obsVec

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.lsFarField2D_eq_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.lsFarField2D_eq_inner

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_obsVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_obsVec_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.densityBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.densityBound

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_inc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_inc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_obs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_obs

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.totalOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.totalOp

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_incidentPlaneWave2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_incidentPlaneWave2D_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_ffData_inc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_ffData_inc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_ffData_obs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.hasDensity_ffData_obs

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ae_norm_le_volX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ae_norm_le_volX

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_ffData_sub_le_of_arcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_ffData_sub_le_of_arcs

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData_eq_of_arcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData_eq_of_arcs

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcFarFieldBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcFarFieldBound2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcConst2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExp2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExp2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcRate2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcRate2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcFarFieldBound2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcFarFieldBound2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.one_le_arcConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.one_le_arcConst2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExp2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExp2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExp2D_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcExp2D_le_one

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData2D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.ffData2D_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.densityBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.densityBound_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_ffData2D_sub_le_arcRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.norm_ffData2D_sub_le_arcRate

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.limitedAperture_uniqueness2D_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_arcRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_arcRate

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcNoiseLevel2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcNoiseLevel2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcStabilityConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.arcStabilityConst2D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability.integral_norm_sq_sub_le_log_of_arcs
