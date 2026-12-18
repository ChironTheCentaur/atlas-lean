/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent

/-!
# Sobolev-scaling stability exponents (AF7): standard axioms only

Every public theorem of `SobolevScalingStabilityExponent` uses only the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.SobolevScalingStabilityExponent

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_sub_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_sub_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.fourier_sub_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.fourier_sub_apply

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.HasSobolevBound.of_ae_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.HasSobolevBound.of_ae_sub

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rpow_two_mul_le_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rpow_two_mul_le_split

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.HasSobolevBound.integral_weighted_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.HasSobolevBound.integral_weighted_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_toLp_sq_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_toLp_sq_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.log_inv_pos_of_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.log_inv_pos_of_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rpow_neg_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rpow_neg_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sqrt_le_of_le_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sqrt_le_of_le_mul_rpow

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sq_le_of_le_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sq_le_of_le_mul_rpow

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rpow_neg_le_of_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rpow_neg_le_of_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_log_inv_le_log_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_log_inv_le_log_div

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_mul_log_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_mul_log_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.le_mul_rpow_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.le_mul_rpow_of_split

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_logModulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_logModulus

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.SobolevLogStabilityBound.exists_noiseLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.SobolevLogStabilityBound.exists_noiseLevel

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.SobolevLogStabilityBound.sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.SobolevLogStabilityBound.sq_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.theta2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.theta2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.two_mul_theta2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.two_mul_theta2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_zero

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_pos

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_le

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_strictMonoOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevScaleExponent_strictMonoOn

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_sobolevScaleExponent_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_sobolevScaleExponent_atTop

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_sobolevScaleExponent_nhdsGT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_sobolevScaleExponent_nhdsGT

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_pos'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_pos'

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_lt_two_thirds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_lt_two_thirds

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_strictMonoOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_strictMonoOn

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_rateExponent_nhdsGT_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_rateExponent_nhdsGT_zero

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_rateExponent_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.tendsto_rateExponent_atTop

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_div_theta2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_div_theta2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_div_rateExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_div_rateExponent

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.theta2D_le_half_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.theta2D_le_half_iff

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_le_half_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateExponent_le_half_iff

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass2D.integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass2D.integrable

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass2D.memLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass2D.memLp

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass2D.hasSobolevBound_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass2D.hasSobolevBound_sub

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_norm_sq_sub_le_full2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_norm_sq_sub_le_full2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sqrt_integral_norm_sq_sub_le_full2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sqrt_integral_norm_sq_sub_le_full2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.arcStabilityConst2D_nonneg'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.arcStabilityConst2D_nonneg'

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.arcNoiseLevel2D_pos'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.arcNoiseLevel2D_pos'

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.arcNoiseLevel2D_lt_one'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.arcNoiseLevel2D_lt_one'

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_norm_sq_sub_le_arcs2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_norm_sq_sub_le_arcs2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_arcs2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_full2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_arcs2D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.contrastExt_sub_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.contrastExt_sub_ae

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass3D.hasSobolevBound_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.InSobolevClass3D.hasSobolevBound_sub

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateConst_nonneg'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.rateConst_nonneg'

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.fullNoiseLevel3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.fullNoiseLevel3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.capsNoiseLevel3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.capsNoiseLevel3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_log_inv_le_log_dataLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.half_log_inv_le_log_dataLevel

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_sub_le_log_full3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_sub_le_log_full3D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_sub_le_log_caps3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.norm_sub_le_log_caps3D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.integral_weighted_fourier_sub_le_full3D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_full3D

/--
info: 'MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent.sobolevLogStabilityBound_caps3D

end MathlibExtTest.Analysis.Scattering.SobolevScalingStabilityExponent
