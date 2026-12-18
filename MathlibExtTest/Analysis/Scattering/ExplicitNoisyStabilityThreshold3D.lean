/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D`

Axiom hygiene checks for the explicit noise threshold `δ₀` of the noisy plane-wave rate (rung R6c).
-/

namespace MathlibExtTest.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D

open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.mul_exp_rpow_le_exp_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_exp_rpow_le_exp_of_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.logThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms logThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.le_rpow_inv_of_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_rpow_inv_of_rpow_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.rate_conditions_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate_conditions_of_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.le_log_dataLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_log_dataLevel

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.stepConst_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepConst_mono

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.classMassBar_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms classMassBar_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.rpow_half_volume_le_ballVol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_half_volume_le_ballVol

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.classSourceMass_le_classMassBar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms classSourceMass_le_classMassBar

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.boxWaveConst_le_boxWaveBar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxWaveConst_le_boxWaveBar

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.noiseThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.norm_sub_le_rate_of_noisy_farField_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_threshold

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.explicitNoiseThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitNoiseThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.norm_sub_le_rate_of_noisy_farField_explicitThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_explicitThreshold

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.noisyPlaneWaveStabilityRateExplicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyPlaneWaveStabilityRateExplicit

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D.physical_diffraction_tomography_3D_rate_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_rate_threshold

end MathlibExtTest.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
