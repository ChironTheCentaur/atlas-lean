/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D

/-!
# Limited-Angle Cone 3D Diffraction Tomography: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D` and confirms
each depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.LimitedAngleConeTomography3D

open MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.norm_e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_e3

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.isCompact_coneAperture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_coneAperture

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.ewaldCoverage_eq_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ewaldCoverage_eq_image

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.isCompact_ewaldCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompact_ewaldCoverage

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.measurableSet_missingConeMask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_missingConeMask

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.missingConeMask_subset_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms missingConeMask_subset_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.closedBall_subset_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_subset_cube

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.missingConeMask_subset_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms missingConeMask_subset_cube

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.exists_unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.norm_half_add_sqrt_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_half_add_sqrt_smul

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.inner_e3_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_e3_le_one

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.mem_ewaldCoverage_of_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_ewaldCoverage_of_rep

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.smul_scaled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_scaled

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.norm_scaled_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_scaled_le_two

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.missingConeMask_eq_empty_of_cos_eq_neg_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms missingConeMask_eq_empty_of_cos_eq_neg_one

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.mem_missingConeMask_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_missingConeMask_pole

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.porousOnLines_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnLines_mono

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.missingConeMask_subset_closedBall_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms missingConeMask_subset_closedBall_pole

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.porousOnLines_missingConeMask_nearFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms porousOnLines_missingConeMask_nearFull

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.exists_nearFull_aperture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nearFull_aperture

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.helmholtz3D_noisy_qN_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_noisy_qN_law

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.limitedAngleSystem_firstBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAngleSystem_firstBorn

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.limitedAngleCone_fup_noisy_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAngleCone_fup_noisy_recovery

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.limitedAngleCone_nearFull_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAngleCone_nearFull_witness

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.norm_sq_orth_comb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_orth_comb

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.exists_isOpen_subset_ewaldCoverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isOpen_subset_ewaldCoverage

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.norm_cexp_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_line

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.fourierLine_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierLine_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.differentiable_fourierLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_fourierLine

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.fourier_eq_zero_of_eq_zero_on_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_zero_of_eq_zero_on_open

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.ae_eq_zero_of_fourier_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_fourier_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.fourier_eq_zero_of_ewaldCoverage_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_zero_of_ewaldCoverage_cap

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.coneAperture_contains_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coneAperture_contains_cap

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.scatteredSourceFun_incidentPlaneWave_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteredSourceFun_incidentPlaneWave_ae

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.integrable_indicator_supportedL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_indicator_supportedL2

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.limitedAngleCone_born_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAngleCone_born_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.LimitedAngleConeTomography3D.limitedAngleCone_aperture_born_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAngleCone_aperture_born_uniqueness

end MathlibExtTest.Analysis.Scattering.LimitedAngleConeTomography3D
