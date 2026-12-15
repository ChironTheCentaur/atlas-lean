/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D`

Axiom hygiene checks: every theorem of the non-uniform Fourier sampling tomography module depends
only on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.NonUniformFourierSamplingTomography3D

open MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.IsSamplingFrame.sqrt_mul_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSamplingFrame.sqrt_mul_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.IsSamplingFrame.norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSamplingFrame.norm_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.samplingFrame_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms samplingFrame_stability

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.samplingFrame_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms samplingFrame_injective

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.samplingFrame_leastSquares_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms samplingFrame_leastSquares_stability

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.isSamplingFrame_of_perturbation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSamplingFrame_of_perturbation

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.not_isSamplingFrame_of_infinite_dimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_isSamplingFrame_of_infinite_dimensional

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.re_inner_frameOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_inner_frameOp

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.IsSamplingFrame.norm_adjoint_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSamplingFrame.norm_adjoint_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.IsSamplingFrame.norm_frameOp_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsSamplingFrame.norm_frameOp_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_landweberStep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_landweberStep_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.neumannFactor_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neumannFactor_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_landweberIter_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_landweberIter_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_landweberIter_exact_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_landweberIter_exact_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.tendsto_landweberIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_landweberIter

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.fourierSample_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierSample_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.measurableSet_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_cube

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_le_of_mem_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_mem_cube

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.volume_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_cube

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.volume_cube_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_cube_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.integrableOn_phase_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_phase_cube

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.integral_phase_Ioc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_phase_Ioc

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.cubeChar_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubeChar_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.gridNode_sub_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridNode_sub_apply

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.gridFreq_eq_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms gridFreq_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.cubeChar_gridNode_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubeChar_gridNode_sub

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.phase_mul_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_mul_phase

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.fourierSample_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierSample_trigPoly

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.fourierSample_trigPoly_gridNode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierSample_trigPoly_gridNode

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_phase_sub_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_phase_sub_phase_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.measureReal_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measureReal_cube

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_cubeChar_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cubeChar_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.sum_norm_le_sqrt_card_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_norm_le_sqrt_card_mul

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_sub_fourierSample_trigPoly_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_fourierSample_trigPoly_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.integral_normSq_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_normSq_trigPoly

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.sampleOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sampleOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.card_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_grid

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.isSamplingFrame_gridNode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSamplingFrame_gridNode

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_sampleOp_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sampleOp_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.jittered_isSamplingFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jittered_isSamplingFrame

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.bornFarField_eq_fourierSample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornFarField_eq_fourierSample

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.exists_ewald_realisation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ewald_realisation

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.norm_gridNode_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gridNode_le

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.exists_aligned_ewald_samples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_aligned_ewald_samples

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.bornSampleData_eq_sampleOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornSampleData_eq_sampleOp

/--
info: 'MathlibExt.Analysis.Scattering.NonUniformFourierSamplingTomography3D.nonUniform_fourier_sampling_tomography_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonUniform_fourier_sampling_tomography_3D

end MathlibExtTest.Analysis.Scattering.NonUniformFourierSamplingTomography3D
