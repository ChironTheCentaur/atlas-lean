/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D

/-!
# Monostatic Backscattering Tomography 3D: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D` and
confirms each depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BackscatteringMonostaticTomography3D

open MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.planeWaveFun_eq_farFieldKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWaveFun_eq_farFieldKernel

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.farFieldAmplitude3D_monostatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_monostatic

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.volume_ne_top_of_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_ne_top_of_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.monoPairing_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoPairing_sub

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoPairing_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoPairing_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_totalField_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_totalField_sub_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField_sub_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoDouble_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoDouble_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoData_sub_born_sub_double_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoData_sub_born_sub_double_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoData_sub_born_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoData_sub_born_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.mono_fourierFrequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mono_fourierFrequency

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.monoBorn_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoBorn_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.dsConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dsConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.tsConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.sqrt_volume_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_volume_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.born_factor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_factor_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoDouble_le_dsConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoDouble_le_dsConst

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoData_sub_fourier_sub_double_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoData_sub_fourier_sub_double_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoData_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoData_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.fourier_neg_eq_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_neg_eq_conj

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.monoBorn_neg_eq_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoBorn_neg_eq_conj

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.fourier_apply_isometry_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_apply_isometry_of_ae

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.monoBorn_eq_of_isRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoBorn_eq_of_isRadial

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.not_isRadial_of_monoBorn_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isRadial_of_monoBorn_ne

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_unitE0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unitE0

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_monoDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.measurable_monoDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_monoDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.mono_frequency_monoDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mono_frequency_monoDir

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.hemisphere_or_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hemisphere_or_neg

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.eq_of_monoBorn_eq_hemisphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_monoBorn_eq_hemisphere

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.measurable_hemiToFourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_hemiToFourier

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_hemiToFourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_hemiToFourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.hemi_recon_sub_spectralProj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hemi_recon_sub_spectralProj_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.half_le_sin_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_sin_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.monoBorn_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoBorn_zero

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.contrastExt_constContrast_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastExt_constContrast_ae

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.isRealContrast_constContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isRealContrast_constContrast

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.norm_constContrast_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_constContrast_le

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.fourier_im_pos_of_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_im_pos_of_indicator

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.witness_ball_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_ball_geometry

/--
info: 'MathlibExt.Analysis.Scattering.BackscatteringMonostaticTomography3D.exists_nonradial_monostatic_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonradial_monostatic_witness

end MathlibExtTest.Analysis.Scattering.BackscatteringMonostaticTomography3D
