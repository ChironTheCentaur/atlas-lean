/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D

/-!
# 2D noisy stability with explicit constant: API checks

Every declaration of `NoisyPlaneWaveExplicitConstant2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_le_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutoff_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.norm_linCutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.norm_linCutoff_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.lipschitzWith_linCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.lipschitzWith_linCutoff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.tsupport_linCutoff_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.tsupport_linCutoff_subset

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutPot

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutLip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutLip

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutPot_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.linCutPot_eq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.norm_linCutPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.norm_linCutPot_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.isLipB_linCutPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.isLipB_linCutPot

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairD2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairD2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairK2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairK2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitRateConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitRateConst2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitStabilityConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitStabilityConst2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairD2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairD2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairK2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitPairK2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitRateConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitRateConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitStabilityConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.explicitStabilityConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_of_noisy_farField_explicitDK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_of_noisy_farField_explicitDK

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicitC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicitC

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D.integral_norm_sq_sub_le_log_rate_explicit_const
