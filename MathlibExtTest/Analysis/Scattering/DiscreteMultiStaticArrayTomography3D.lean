/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D

/-!
# Discrete Multistatic Array Tomography in 3D: API Checks

Verifies every declaration of `MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D

open MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.neumannRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannRatio

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.neumannRatio_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannRatio_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_volumeOp_le_neumannRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_volumeOp_le_neumannRatio

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_volumeOp_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_volumeOp_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.totalField3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalField3D

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.totalField3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalField3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_le_of_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_totalField3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField3D_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_totalField3D_sub_incident_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField3D_sub_incident_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.multistaticMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multistaticMatrix

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.bornMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornMatrix

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.multistaticRemainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multistaticRemainder

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.multistaticMatrix_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multistaticMatrix_transpose

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.multistaticMatrix_aligned_isSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multistaticMatrix_aligned_isSymm

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldAmplitude3D_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_sub

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.multistaticMatrix_eq_born_add_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multistaticMatrix_eq_born_add_remainder

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_exp_neg_I_mul_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_neg_I_mul_inner

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_farFieldAmplitude3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldAmplitude3D_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.remainderScale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remainderScale

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.remainderScale_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remainderScale_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_multistaticRemainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_multistaticRemainder_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.sum_norm_sq_multistaticRemainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_multistaticRemainder_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.sum_norm_sq_mulVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_mulVec_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.sum_norm_sq_remainder_mulVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_sq_remainder_mulVec_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.re_inner_self_eq_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_self_eq_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.normalOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalOp

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.gramShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gramShift

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.normalOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.gramShift_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gramShift_apply

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_le_of_normalOp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_normalOp_eq

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.eq_zero_of_normalOp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_normalOp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.gramShift_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gramShift_injective

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.gramShiftEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gramShiftEquiv

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.tikhonovCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tikhonovCLM

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.normalOp_tikhonovCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalOp_tikhonovCLM

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_tikhonovCLM_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonovCLM_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_tikhonovCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonovCLM_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.tikhonovCLM_apply_sub_of_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tikhonovCLM_apply_sub_of_source

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_tikhonov_sub_le_of_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonov_sub_le_of_source

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_tikhonov_sub_le_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_tikhonov_sub_le_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.arrayVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arrayVec

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.arrayVec_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arrayVec_sub

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.arrayVec_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arrayVec_add

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_arrayVec_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_arrayVec_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_arrayVec_multistaticRemainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_arrayVec_multistaticRemainder_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.integrable_farField_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_farField_integrand

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldAmplitude3D_add_eta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_add_eta

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldAmplitude3D_smul_eta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_smul_eta

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.bornArrayLin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornArrayLin

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.bornArrayCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornArrayCLM

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.bornArrayCLM_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornArrayCLM_apply

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.multistatic_tikhonov_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multistatic_tikhonov_error_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.QuadratureMesh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuadratureMesh

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.QuadratureMesh.sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuadratureMesh.sum

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_quadrature_sub_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_quadrature_sub_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.tendsto_quadrature_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_quadrature_integral

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_LInf_le_of_ae_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_LInf_le_of_ae_bound

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_incidentPlaneWave_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_incidentPlaneWave_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_totalField3D_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField3D_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_recipPairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_recipPairing_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldLip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldLip

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldMax

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldLip_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldLip_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldMax_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldMax_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_farField_le_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_le_max

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.dist_farField_transmitter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_farField_transmitter_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.dist_farField_receiver_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_farField_receiver_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldOperator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldOperator

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.discreteFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discreteFarField

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.dist_farField_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_farField_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.norm_discreteFarField_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_discreteFarField_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.tendsto_discrete_farFieldOperator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_discrete_farFieldOperator

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.farFieldAmplitude3D_indicator_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_indicator_forward

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.exists_small_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_small_source

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.bornArrayCLM_unitBall_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornArrayCLM_unitBall_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.neumannRatio_lt_one_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannRatio_lt_one_of

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.remainderScale_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remainderScale_pos

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.exists_source_contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_source_contrast

/--
info: 'MathlibExt.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D.exists_ball_multistatic_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ball_multistatic_witness

end MathlibExtTest.Analysis.Scattering.DiscreteMultiStaticArrayTomography3D
