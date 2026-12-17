/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D

/-!
# Radiative Transport (Linear Boltzmann) Tomography in `ℝ³`: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D` and confirms each depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D

open MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.hasDerivAt_rayIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_rayIntegral

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.hasDerivAt_rayBallistic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_rayBallistic

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.eq_rayBallistic_of_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_rayBallistic_of_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.rayBallistic_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayBallistic_pos

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.rayIntegral_eq_neg_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayIntegral_eq_neg_log

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.rayIntegral_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayIntegral_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.rayIntegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayIntegral_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.rayBallistic_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayBallistic_le_one

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.exp_neg_le_rayBallistic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_le_rayBallistic

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.eq_deriv_neg_log_rayBallistic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_deriv_neg_log_rayBallistic

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.eq_of_rayBallistic_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_rayBallistic_eq

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_log_sub_log_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_log_sub_log_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_rayIntegral_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_rayIntegral_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_exp_neg_sub_exp_neg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_exp_neg_sub_exp_neg_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_rayBallistic_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_rayBallistic_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_rayIntegral_sub_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_rayIntegral_sub_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.hasDerivAt_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_escape

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.continuous_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_escape

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.escape_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms escape_pos

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.integral_mul_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_escape

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_integral_scatter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_integral_scatter_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.one_sub_rayBallistic_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sub_rayBallistic_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.one_sub_exp_neg_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sub_exp_neg_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.continuous_rayProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_rayProfile

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.continuous_extinction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_extinction

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.hasDerivAt_ballisticFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_ballisticFactor

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.eq_ballisticFactor_of_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_ballisticFactor_of_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.ballisticFactor_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballisticFactor_pos

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.xrayTransform_eq_neg_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xrayTransform_eq_neg_log

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.sigma_eq_deriv_neg_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sigma_eq_deriv_neg_log

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.sigma_eq_of_ballisticFactor_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sigma_eq_of_ballisticFactor_eq

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_xrayTransform_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_xrayTransform_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_ballisticFactor_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_ballisticFactor_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_xrayTransform_sub_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_xrayTransform_sub_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.ballisticFactor_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballisticFactor_const

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.isRTESolution_rteSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRTESolution_rteSolution

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.isRTESolution_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRTESolution_unique

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.eq_rteSolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_rteSolution

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.hasSum_neumann' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_neumann

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.norm_le_of_isRTESolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_isRTESolution

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.norm_neumann_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_neumann_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.opNorm_neumann_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opNorm_neumann_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.collision_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collision_expansion

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.norm_multiple_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_multiple_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.norm_sub_le_of_isRTESolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_isRTESolution

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.albedoOp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms albedoOp_eq

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.opNorm_single_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opNorm_single_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.opNorm_multiple_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opNorm_multiple_le

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_inner_sub_le_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_sub_le_of_separated

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.tendsto_inner_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_inner_of_separated

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.tendsto_neg_log_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_neg_log_inner

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.abs_xrayTransform_sub_le_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_xrayTransform_sub_le_of_separated

/--
info: 'MathlibExt.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D.inner_eq_of_separated_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_of_separated_zero

end MathlibExtTest.Analysis.Scattering.RadiativeTransportBoltzmannTomography3D
