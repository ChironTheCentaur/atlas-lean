/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D

/-!
# Non-Self-Adjoint Optical Potential Tomography in 3D: API Checks

Verifies the theorems of
`MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D

open MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.im_inner_sub_smul_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_inner_sub_smul_one

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.sq_le_norm_mul_norm_sub_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_le_norm_mul_norm_sub_smul

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.lower_bound_of_isAbsorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_bound_of_isAbsorbing

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.ker_sub_smul_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_sub_smul_eq_bot

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.range_sub_smul_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_sub_smul_eq_top

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.exists_resolvent_of_isAbsorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_resolvent_of_isAbsorbing

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.isAbsorbing_sub_I_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAbsorbing_sub_I_smul

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.resolvent_upper_half_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_upper_half_plane

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.resolvent_real_axis_of_strict_absorption' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolvent_real_axis_of_strict_absorption

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.optical_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optical_decomp

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.coeFn_contrastOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_contrastOf

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.im_contrastOf_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_contrastOf_ae

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.integrable_im_mul_normSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_im_mul_normSq

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.absorption_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorption_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.extinction_sub_radiation_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extinction_sub_radiation_eq

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.extinction_sub_radiation_eq_opticalIm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extinction_sub_radiation_eq_opticalIm

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.strict_absorption_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_absorption_deficit

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.absorption_deficit_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absorption_deficit_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.norm_le_of_norm_volumeOp_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_norm_volumeOp_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.ae_norm_ge_of_norm_volumeOp_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_ge_of_norm_volumeOp_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.lower_field_bound_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_field_bound_pos

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.strict_absorption_deficit_of_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_absorption_deficit_of_small

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.exists_strictly_absorbing_ball_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_strictly_absorbing_ball_witness

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.norm_exp_neg_I_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_neg_I_inner

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.continuous_exp_neg_I_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_exp_neg_I_inner

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.integrable_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.integrable_conj_coe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conj_coe

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.bornFarField_eq_transform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_eq_transform

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.conj_xTransform_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_xTransform_neg

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.ofReal_opticalRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_opticalRe

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.ofReal_opticalIm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_opticalIm

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.xTransform_opticalRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xTransform_opticalRe

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.xTransform_opticalIm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xTransform_opticalIm

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.smul_sub_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_sub_swap

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.transform_opticalRe_eq_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transform_opticalRe_eq_born

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.transform_opticalIm_eq_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transform_opticalIm_eq_born

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.norm_transform_opticalRe_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_transform_opticalRe_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.norm_transform_opticalIm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_transform_opticalIm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.im_bornFarField_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_bornFarField_forward

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.im_bornFarField_forward_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_bornFarField_forward_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.xTransform_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xTransform_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.exists_wavenumber_directions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_wavenumber_directions

/--
info: 'MathlibExt.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D.born_separate_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_separate_uniqueness

end MathlibExtTest.Analysis.Scattering.NonSelfAdjointOpticalPotentialTomography3D
