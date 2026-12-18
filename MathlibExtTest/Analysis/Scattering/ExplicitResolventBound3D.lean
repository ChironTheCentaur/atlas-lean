/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ExplicitResolventBound3D`

Axiom hygiene checks for the explicit resolvent bound `Λ(k, R, M)` (rungs E2b-2 and E3 of the
explicit resolvent bound).
-/

namespace MathlibExtTest.Analysis.Scattering.ExplicitResolventBound3D

open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.ballVol_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballVol_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.massBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms massBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.helmholtzBoundRadial_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzBoundRadial_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.ibW0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibW0_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.ibW1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibW1_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.ibD0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibD0_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.ibD1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ibD1_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.shellM₁_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellM₁_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.shellM₂_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellM₂_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.shellP_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellP_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.shellQ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellQ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.kappa_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kappa_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.hahnerC_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerC_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.couplingZ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms couplingZ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.one_le_linA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_linA

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.ampH_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampH_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.psiC_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms psiC_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.energyConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energyConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.lowerConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowerConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.explicitResolventBound_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitResolventBound_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.measureReal_le_ballVol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureReal_le_ballVol

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.isFiniteMeasure_restrict_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFiniteMeasure_restrict_X

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.integral_norm_mul_le_massBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_mul_le_massBound

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.passive_lInfToSupportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms passive_lInfToSupportedL2

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.pow_ten_le_aux' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pow_ten_le_aux

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_farField_pow_ten_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_pow_ten_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_farField_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.integrable_srcF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_srcF

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.srcF_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms srcF_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.integral_norm_srcF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_srcF

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.integral_srcF_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_srcF_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.helmholtzVolumeRaw_eq_srcF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_eq_srcF

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.log_cut_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_cut_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.nearField_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearField_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.memLp_two_and_integral_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_and_integral_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.exists_truncatedPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_truncatedPotential

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_cutoffCommutator_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutoffCommutator_shell_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_source_le_on_X' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_source_le_on_X

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.cutoff_source_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_source_estimate

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_le_of_ae_bound_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_ae_bound_top

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.integrable_norm_sq_lInf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_sq_lInf

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_helmholtzVolumeRaw_le_kappa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeRaw_le_kappa

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_le_and_integral_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_and_integral_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.couplingZ_mul_shellQ_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms couplingZ_mul_shellQ_mul_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.sqrt_le_of_integral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_le_of_integral_bound

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.false_of_lt_lowerConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms false_of_lt_lowerConst

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.shell_bounds_of_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shell_bounds_of_farField

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.one_le_of_shell_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_of_shell_bounds

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.lowerConst_le_of_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowerConst_le_of_norm_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.lowerConst_le_norm_sub_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowerConst_le_norm_sub_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_lsResolvent_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsResolvent_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.norm_sub_le_rate_of_noisy_farField_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.explicitResolventBoundPassive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitResolventBoundPassive

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound3D.physical_diffraction_tomography_3D_rate_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_rate_explicit

end MathlibExtTest.Analysis.Scattering.ExplicitResolventBound3D
