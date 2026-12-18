/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D

/-!
# 2D noisy stability with explicit noise level: API checks

Every declaration of `NoisyPlaneWaveExplicitThreshold2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.noisyThreshold2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.noisyThreshold2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.logRateNoiseLevel2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.logRateNoiseLevel2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.explicitNoiseLevel2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.explicitNoiseLevel2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.logRateNoiseLevel2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.logRateNoiseLevel2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.logRateNoiseLevel2D_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.logRateNoiseLevel2D_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.explicitNoiseLevel2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.explicitNoiseLevel2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.explicitNoiseLevel2D_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.explicitNoiseLevel2D_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.integral_norm_sq_sub_le_of_noisy_farField_explicitT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.integral_norm_sq_sub_le_of_noisy_farField_explicitT

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.integral_norm_sq_sub_le_log_rate_explicitT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.integral_norm_sq_sub_le_log_rate_explicitT

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.integral_norm_sq_sub_le_log_rate_explicit_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D.integral_norm_sq_sub_le_log_rate_explicit_threshold
