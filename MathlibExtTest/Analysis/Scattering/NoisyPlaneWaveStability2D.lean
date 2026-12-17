/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D

/-!
# Noisy 2D plane-wave far-field data: API checks

Every theorem of `NoisyPlaneWaveStability2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_mul_le_eLpNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_mul_le_eLpNorm

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_incidentPlaneWave2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_incidentPlaneWave2D_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_totalField2D_planeWave_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_totalField2D_planeWave_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_sub_mul_totalField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_sub_mul_totalField_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_farField2D_dualSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_farField2D_dualSource_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.dualSource_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.dualSource_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.noisyDualRunge2D_cauchySchwarz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.noisyDualRunge2D_cauchySchwarz

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_mul_le_of_noisyDualRunge2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_mul_le_of_noisyDualRunge2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_sub_mul_mul_le_of_noisy_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_sub_mul_mul_le_of_noisy_farField

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_sub_mul_mul_le_of_noisy_farField_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D.norm_integral_sub_mul_mul_le_of_noisy_farField_isBddc
