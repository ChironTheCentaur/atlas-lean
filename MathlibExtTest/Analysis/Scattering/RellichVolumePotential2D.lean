/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.RellichVolumePotential2D

/-!
# Rellich's lemma for 2D volume potentials: API checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.RellichVolumePotential2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.RellichVolumePotential2D

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_exp_le_exp_norm'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_exp_le_exp_norm'

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.differentiable_integral_exp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.differentiable_integral_exp_mul

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fourier_eq_integral_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fourier_eq_integral_exp

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.eq_zero_of_frequently_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.eq_zero_of_frequently_real

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integral_exp_eq_zero_of_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integral_exp_eq_zero_of_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_integral_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_integral_exp_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.le_norm_sq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.le_norm_sq_sub

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integral_eq_integral_add_mul_I_of_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integral_eq_integral_add_mul_I_of_decay

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fiber_integral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fiber_integral_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.exists_orthonormalBasis_one_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.exists_orthonormalBasis_one_eq

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.sq_coord_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.sq_coord_null

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integral_fourierInv_div_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integral_fourierInv_div_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fourier_ae_eq_L2_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fourier_ae_eq_L2_R2

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_den_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_den_ge

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_fourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_fourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.continuous_fourier_R2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.continuous_fourier_R2

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_fourier_le_dist_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_fourier_le_dist_sphere

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.domBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.domBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_div_den_le_domBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_div_den_le_domBound

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integrable_domBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.integrable_domBound

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.continuousAt_dampedGreen2D_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.continuousAt_dampedGreen2D_of_ne

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_dampedGreen2D_mul_source_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.norm_dampedGreen2D_mul_source_le

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.damped_potential2D_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.damped_potential2D_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.tendsto_fourier_side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.tendsto_fourier_side

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.volumePotential2D_eq_zero_of_fourier_circle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.volumePotential2D_eq_zero_of_fourier_circle

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fourier_smul_eq_farField_integral2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.fourier_smul_eq_farField_integral2D

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.farFieldCoeff2D_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.farFieldCoeff2D_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RellichVolumePotential2D.rellich_volumePotential2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.RellichVolumePotential2D.rellich_volumePotential2D

end MathlibExtTest.Analysis.Scattering.RellichVolumePotential2D
