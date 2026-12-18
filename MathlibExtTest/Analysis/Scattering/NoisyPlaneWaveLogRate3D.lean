/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D`

Axiom hygiene checks for the logarithmic rate step of the noisy plane-wave stability line (R4).
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyPlaneWaveLogRate3D

open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.mul_exp_neg_half_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_exp_neg_half_le_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.le_log_rate_of_exp_add_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_log_rate_of_exp_add_inv

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.cgoRatio_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRatio_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.cgoError_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoError_le_inv

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.norm_contrastL2_le_of_fourier_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le_of_fourier_ball

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.norm_contrastL2_le_log_of_fourier_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le_log_of_fourier_bound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D.norm_sub_le_log_of_noisy_farField_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_log_of_noisy_farField_passive

end MathlibExtTest.Analysis.Scattering.NoisyPlaneWaveLogRate3D
