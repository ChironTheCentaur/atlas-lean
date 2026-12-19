/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D

/-!
# 2D noisy plane-wave stability assembly: API checks

Every declaration of `NoisyPlaneWaveStabilityAssembly2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.shellBound2D_mono_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.shellBound2D_mono_eps

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.dualRungeTerm2D_mono'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.dualRungeTerm2D_mono'

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.dualRungeModulus2D_mono'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.dualRungeModulus2D_mono'

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifSourceMass2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifSourceMass2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifSourceMass2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifSourceMass2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifPairingBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifPairingBound2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifPairingBound2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.unifPairingBound2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.noisyPairingBound_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.noisyPairingBound_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.tendsto_unifPairingBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.tendsto_unifPairingBound2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_cgoExp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_cgoExp_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_le_norm_oneLp_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_le_norm_oneLp_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.cgoSize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.cgoSize

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.cgoSize_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.cgoSize_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.eLpNorm_cgo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.eLpNorm_cgo_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_norm_le_mul_eLpNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_norm_le_mul_eLpNorm

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_norm_cgo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_norm_cgo_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.eLpNorm_comp_toR2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.eLpNorm_comp_toR2_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.lipschitzWith_mul_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.lipschitzWith_mul_of_bounds

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.cutPotBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.cutPotBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_cutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_cutoff_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_helmholtzPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_helmholtzPot_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_cutPot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.norm_cutPot_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.isLipB_cutPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.isLipB_cutPot

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.exists_lipschitzWith_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.exists_lipschitzWith_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_ballX_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_ballX_eq

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_norm_sq_sub_le_of_noisy_farField_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.integral_norm_sq_sub_le_of_noisy_farField_unif

/--
info: 'MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.exists_noise_level_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D.exists_noise_level_unif
