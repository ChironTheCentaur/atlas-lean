/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D

/-!
# Multi-Frequency Inverse Source Tomography in `ℝ³`: API and soundness checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D` depends only on
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D

open MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.integral_farExp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_farExp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.sourceFarField_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sourceFarField_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.fourier_eq_four_pi_mul_sourceFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_four_pi_mul_sourceFarField

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_unit_smul_of_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unit_smul_of_norm

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.shell_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_param

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.isNonRadiating_iff_fourier_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonRadiating_iff_fourier_sphere

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.helmholtzGreen3D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_neg

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.helmholtzGreen3D_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzGreen3D_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.volume_lt_top_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_lt_top_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.integrableOn_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_farNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farNorm

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.farConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_ofReal_mul_expI_sub_expI_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ofReal_mul_expI_sub_expI_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_farKernel_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farKernel_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_farKernel_receiver_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farKernel_receiver_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.measurable_farExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_farExp

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_farNorm_radiatedField_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farNorm_radiatedField_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.tendsto_div_atTop_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_div_atTop_zero

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.tendsto_farNorm_radiatedField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_farNorm_radiatedField

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_radiatedField_le_of_isNonRadiating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_radiatedField_le_of_isNonRadiating

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.isNonRadiating_iff_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonRadiating_iff_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.denseFreq_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseFreq_Ioi

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.denseFreq_posRat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseFreq_posRat

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.dense_shellSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dense_shellSet

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.fourier_eq_of_farField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_of_farField_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.integrable_indicator_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_indicator_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.memLp_two_indicator_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_indicator_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.indicator_ae_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indicator_ae_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.source_ae_eq_of_farField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms source_ae_eq_of_farField_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_shellDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_shellDir

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.shell_param_dir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_param_dir

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.four_pi_mul_sourceFarField_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_pi_mul_sourceFarField_shell

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.bandRecon_sourceFarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bandRecon_sourceFarField

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.continuous_fourierChar_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierChar_inner

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_fourierChar_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourierChar_inner

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.tendsto_bandRecon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bandRecon

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.tendsto_bandRecon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bandRecon_source

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_bandRecon_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bandRecon_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.integral_rpow_two_eq_of_eLpNorm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_rpow_two_eq_of_eLpNorm_eq

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.plancherel_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms plancherel_R3

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.norm_fourier_le_of_farField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le_of_farField_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.integral_norm_sq_le_of_farField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_le_of_farField_le

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.bumpSchwartz_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSchwartz_apply

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.bumpSchwartz_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSchwartz_zero

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.tsupport_bumpSchwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_bumpSchwartz

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.fourier_helmholtzImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_helmholtzImage

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.isNonRadiating_helmholtzImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isNonRadiating_helmholtzImage

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.tsupport_laplacian_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_laplacian_subset

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.helmholtzImage_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzImage_eq_zero_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.eq_zero_of_fourier_eq_zero_off_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_fourier_eq_zero_off_sphere

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.exists_nonRadiating_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonRadiating_source

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.exists_radiating_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_radiating_freq

/--
info: 'MathlibExt.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D.inverse_source_multifrequency_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_source_multifrequency_capstone

end MathlibExtTest.Analysis.Scattering.InverseSourceMultiFrequencyTomography3D
