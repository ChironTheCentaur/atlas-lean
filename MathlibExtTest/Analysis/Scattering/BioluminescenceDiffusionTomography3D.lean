/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D`
-/

open MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.screening_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms screening_pos

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.screening_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms screening_sq

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionGreen3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionGreen3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionGreen3D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionGreen3D_neg

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionGreen3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionGreen3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.norm_diffusionGreen3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_diffusionGreen3D_le

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.measurable_diffusionGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_diffusionGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.fourier_diffusionGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_diffusionGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.laplacian_comp_add_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_add_right

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.integral_diffusionGreen3D_mul_diffusionOp_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_diffusionGreen3D_mul_diffusionOp_zero

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.integral_diffusionGreen3D_mul_diffusionOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_diffusionGreen3D_mul_diffusionOp

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.integrable_diffusionGreen3D_mul_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_diffusionGreen3D_mul_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionPotential_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionPotential_add

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionPotential_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionPotential_smul

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionPotential_diffusionOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionPotential_diffusionOp

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionOp_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionOp_injective

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.laplacian_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionOp_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionOp_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.tsupport_subset_of_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_subset_of_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.tsupport_diffusionOp_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_diffusionOp_subset

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.exists_schwartz_bump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_schwartz_bump

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.exists_nonradiating_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonradiating_source

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.bioluminescence_exterior_nonuniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bioluminescence_exterior_nonuniqueness

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.aeval_diffusionPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aeval_diffusionPoly

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.laplacianCLM_pow_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacianCLM_pow_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.aeval_laplacianCLM_eventuallyEq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aeval_laplacianCLM_eventuallyEq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.aeval_prod_diffusionPoly_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aeval_prod_diffusionPoly_injective

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.multiWavelength_nonradiating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiWavelength_nonradiating

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionGreen3D_eq_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionGreen3D_eq_real

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionGreenReal_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionGreenReal_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.integral_pos_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_pos_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.diffusionPotential_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffusionPotential_pos

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.knownShape_amplitude_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms knownShape_amplitude_recovery

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.pointSourceSignal_eq_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pointSourceSignal_eq_green

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.twoWavelength_pointSource_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoWavelength_pointSource_recovery

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.twoWavelength_pointSource_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoWavelength_pointSource_unique

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.oneWavelength_pointSource_nonuniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms oneWavelength_pointSource_nonuniqueness

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.fluorescenceData_eq_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fluorescenceData_eq_potential

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.fluorescenceData_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fluorescenceData_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.fluorescenceData_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fluorescenceData_smul

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.continuousAt_diffusionGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_diffusionGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.continuous_fluorescence_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fluorescence_integrand

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.fluorescence_knownShape_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fluorescence_knownShape_recovery

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.fluorescence_singleExcitation_nonuniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fluorescence_singleExcitation_nonuniqueness

/--
info: 'MathlibExt.Analysis.Scattering.BioluminescenceDiffusionTomography3D.bioluminescence_diffusion_tomography_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bioluminescence_diffusion_tomography_3D
