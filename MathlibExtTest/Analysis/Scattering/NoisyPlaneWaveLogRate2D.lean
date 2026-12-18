/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D

/-!
# 2D noisy plane-wave stability, explicit logarithmic rate: API checks

Every declaration of `NoisyPlaneWaveLogRate2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rpow_le_max_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rpow_le_max_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.max_one_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.max_one_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.shellBound2D_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.shellBound2D_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateA

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateC

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.ratePre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.ratePre

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateA_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateA_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateA_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateA_sq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateC_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateC_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.ratePre_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.ratePre_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.shellBound2D_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.shellBound2D_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.dualRungeModulus2D_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.dualRungeModulus2D_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.le_rpow_of_main_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.le_rpow_of_main_ineq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.log_threshold_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.log_threshold_facts

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.y_threshold_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.y_threshold_facts

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.innerMass2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.innerMass2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.innerMass2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.innerMass2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.pairPre2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.pairPre2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.pairPre2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.pairPre2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.unifPairingBound2D_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.unifPairingBound2D_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateQ

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateB₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateB₀

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateQ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateQ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateB₀_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateB₀_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.unifPairingBound2D_cgo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.unifPairingBound2D_cgo_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateGamma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateGamma

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateGamma_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateGamma_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.exp_growth_decay_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.exp_growth_decay_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateY₀' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateY₀

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateLogThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateLogThreshold

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateCtot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateCtot

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateLogThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.rateLogThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.exists_cgo_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.exists_cgo_parameter

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.integral_norm_sq_sub_le_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate2D.integral_norm_sq_sub_le_log_rate
