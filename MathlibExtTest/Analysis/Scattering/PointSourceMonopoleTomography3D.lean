/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D

/-!
# Point-Source (Monopole) Helmholtz Tomography in `ℝ³`: API and soundness checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.PointSourceMonopoleTomography3D

open MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.helmholtzGreen3D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_neg

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.helmholtzGreen3D_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.pointSource_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointSource_comm

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_pointSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pointSource

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_helmholtzGreen3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzGreen3D_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.measurable_pointSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_pointSource

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.le_norm_sub_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_sub_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.greenL1Const_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms greenL1Const_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.volume_le_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_le_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.volume_lt_top_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_lt_top_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.lintegral_enorm_green_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_enorm_green_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integrableOn_green_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_green_sub

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integral_norm_green_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_green_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integrableOn_green_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_green_mul

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_integral_green_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_green_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_green_sub_le_of_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_green_sub_le_of_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integrableOn_green_mul_of_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_green_mul_of_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.enorm_le_ofReal_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_le_ofReal_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integrableOn_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.measurable_volPot_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_volPot_integrand

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.stronglyMeasurable_volPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_volPot

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_volPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_volPot_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integrable_doubleKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_doubleKernel

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integral_volPot_mul_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_volPot_mul_symm

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.totalGreen_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalGreen_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.IsLSSolution.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsLSSolution.const_mul

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.IsLSSolution.sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsLSSolution.sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_sub_le_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.eq_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_farNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farNorm

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.farConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_ofReal_mul_expI_sub_expI_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ofReal_mul_expI_sub_expI_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_farKernel_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farKernel_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_farKernel_receiver_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farKernel_receiver_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_farSource_sub_planeWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farSource_sub_planeWave_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_farSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farSource_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_normalizedTotalField_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_normalizedTotalField_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.tendsto_normalizedTotalField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_normalizedTotalField

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.bornLimit_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornLimit_self

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.measurable_farKernel_receiver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_farKernel_receiver

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.measurable_farExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_farExp

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_farExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farExp

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_bornData_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornData_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.tendsto_bornData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornData

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_scatteredData_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scatteredData_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integral_farExp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_farExp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.bornLimit_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornLimit_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.backscatter_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backscatter_eq

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_inv_norm_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inv_norm_smul

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.integrable_indicator_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_indicator_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.memLp_two_indicator_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_indicator_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.indicator_ae_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.contrast_ae_eq_of_pointSourceBornData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrast_ae_eq_of_pointSourceBornData

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.norm_bornRecon_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornRecon_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.isLSSolution_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLSSolution_zero

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.contractionFactor_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contractionFactor_zero

/--
info: 'MathlibExt.Analysis.Scattering.PointSourceMonopoleTomography3D.nearToFar_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearToFar_witness

end MathlibExtTest.Analysis.Scattering.PointSourceMonopoleTomography3D
