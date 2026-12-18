/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D

/-!
# Axiom-Hygiene Tests for `PhysicalFieldRegularity3D`

Verifies that every theorem of the physical-field regularity module (`C¹` volume potential,
gradient weak form of the physical total field, physical box duality) depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhysicalFieldRegularity3D

open MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.lintegral_inv_norm_sub_sq_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_inv_norm_sub_sq_ball

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.lintegral_smul_kernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_smul_kernel_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_setIntegral_smul_kernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_setIntegral_smul_kernel_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.integrable_smul_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_smul_kernel

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.subset_ball_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subset_ball_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.indicator_bound_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_bound_of_subset

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.indicator_bound_of_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_bound_of_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_helmholtzGreen3D_le_inv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_le_inv_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.greenFDeriv1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenFDeriv1_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_greenFDeriv1_le_inv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_greenFDeriv1_le_inv_sq

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.helmholtzGreen3D_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiffAt_helmholtzGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_helmholtzGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutoff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutoff_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutoff_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_le_one

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutGreen_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutGreen_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutGreen_eventuallyEq_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutGreen_eventuallyEq_green

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiff_smoothTransition_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_smoothTransition_one

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiffAt_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiff_cutGreen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cutGreen

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_cutGreen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutGreen_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_cutGreen_le_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutGreen_le_const

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_cutGreen_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutGreen_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.exists_bound_deriv_smoothTransition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_deriv_smoothTransition

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.hasFDerivAt_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_cutoffDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutoffDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.hasFDerivAt_cutGreen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_cutGreen

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_fderiv_cutGreen_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_cutGreen_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_fderiv_cutGreen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_cutGreen_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.isFiniteMeasure_restrict_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFiniteMeasure_restrict_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.integrable_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.hasFDerivAt_cutPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_cutPotential

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.continuous_cutPotentialGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_cutPotentialGrad

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.integrable_green_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_green_smul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.measurable_greenFDeriv1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_greenFDeriv1

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.integrable_greenFDeriv1_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_greenFDeriv1_smul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.integrable_cutGreen_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_cutGreen_smul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.integrable_fderiv_cutGreen_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_fderiv_cutGreen_smul

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_cutPotential_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutPotential_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_cutPotentialGrad_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutPotentialGrad_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.cutRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.two_mul_cutRadius_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_cutRadius_le_one

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.tendsto_cutRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cutRadius

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.tendstoUniformly_cutPotentialGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendstoUniformly_cutPotentialGrad

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.tendsto_cutPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cutPotential

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.hasFDerivAt_volumePotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_volumePotential

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.continuous_volumePotentialGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_volumePotentialGrad

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiff_volumePotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_volumePotential

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.isWeakHelmholtzOn_of_distributional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeakHelmholtzOn_of_distributional

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.helmholtzVolumeRaw_eq_volumePotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_eq_volumePotential

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.coeFn_lInfToSupportedL2_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_lInfToSupportedL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.ae_norm_lInfToSupportedL2_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_lInfToSupportedL2_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiff_planeWaveFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_planeWaveFun

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.contDiff_totalWavefield3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_totalWavefield3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.isWeakHelmholtzOn_totalWavefield3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeakHelmholtzOn_totalWavefield3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.continuousToLInfR3_totalWavefield3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousToLInfR3_totalWavefield3D

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_physical

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.farField_cgo_eq_of_matching_box_cauchy_data_3D_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_cgo_eq_of_matching_box_cauchy_data_3D_physical

/--
info: 'MathlibExt.Analysis.Scattering.PhysicalFieldRegularity3D.norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_physical

end MathlibExtTest.Analysis.Scattering.PhysicalFieldRegularity3D
