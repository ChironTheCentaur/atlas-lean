/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RellichVolumePotential3DND

/-!
# Axiom-Hygiene Tests for `RellichVolumePotential3DND`

Verifies that every theorem of the Rellich volume-potential module (DT closure link 1, rung R3)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.RellichVolumePotential3DND

open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_exp_le_exp_norm'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_le_exp_norm'

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.differentiable_integral_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_integral_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.fourier_eq_integral_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_integral_exp

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.eq_zero_of_frequently_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_frequently_real

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.integral_exp_eq_zero_of_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_exp_eq_zero_of_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_integral_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.le_norm_sq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_norm_sq_sub

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.integral_eq_integral_add_mul_I_of_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_integral_add_mul_I_of_decay

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.fiber_integral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fiber_integral_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.exists_orthonormalBasis_two_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_orthonormalBasis_two_eq

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.sphere_coord_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphere_coord_null

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.integral_fourierInv_div_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fourierInv_div_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_den_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_den_ge

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_fourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.continuous_fourier_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourier_R3

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_fourier_le_dist_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le_dist_sphere

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.domBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_div_den_le_domBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_div_den_le_domBound

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.integrable_domBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_domBound

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_dampedGreen3D_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dampedGreen3D_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.continuousAt_dampedGreen3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_dampedGreen3D

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.norm_source_mul_dampedGreen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_source_mul_dampedGreen_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.damped_potential_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms damped_potential_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.tendsto_damped_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_damped_potential

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.tendsto_fourier_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_fourier_side

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.volumePotential_eq_zero_of_fourier_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volumePotential_eq_zero_of_fourier_sphere

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.fourier_smul_eq_farField_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_smul_eq_farField_integral

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.rellich_volumePotential3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rellich_volumePotential3D

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.ae_norm_le_LInfR3_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_LInfR3_norm

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential3DND.helmholtzVolumeRaw_eq_zero_of_farField_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzVolumeRaw_eq_zero_of_farField_eq_zero

end MathlibExtTest.Analysis.Scattering.RellichVolumePotential3DND
