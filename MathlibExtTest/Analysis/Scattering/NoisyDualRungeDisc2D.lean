/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D

/-!
# 2D noisy dual Runge on a disc: API checks

Every declaration of `NoisyDualRungeDisc2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.memLp_dualSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.memLp_dualSource

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.integrable_dualSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.integrable_dualSource

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualSource_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualSource_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualPotential_veryWeak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualPotential_veryWeak

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_rawFarField_dualSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_rawFarField_dualSource_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.sourceMassConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.sourceMassConst2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.sourceMassConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.sourceMassConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.integral_norm_dualSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.integral_norm_dualSource_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.exists_bound_dualPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.exists_bound_dualPotential

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.aestronglyMeasurable_volumePotential2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.aestronglyMeasurable_volumePotential2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBump2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBump2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellCutoff2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellCutoff2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.contDiff_shellCutoff2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.contDiff_shellCutoff2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellCutoff2D_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellCutoff2D_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellCutoff2D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellCutoff2D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_shellCutoff2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_shellCutoff2D_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.hasCompactSupport_shellCutoff2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.hasCompactSupport_shellCutoff2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₁2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₁2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₂2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₂2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_fderiv_shellCutoff2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_fderiv_shellCutoff2D_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_laplacian_shellCutoff2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_laplacian_shellCutoff2D_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₁2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₁2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₂2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₂2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.aestronglyMeasurable_cutoffCommutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.aestronglyMeasurable_cutoffCommutator

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_cutoffCommutator_shell_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_cutoffCommutator_shell_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualPotential2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualPotential2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.integral_mul_weakSol_eq_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.integral_mul_weakSol_eq_commutator

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBound2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.stripWidth2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.stripWidth2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.stripWidth2D_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.stripWidth2D_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeTerm2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeTerm2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeModulus2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeModulus2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBound2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBound2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBound2D_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellBound2D_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeTerm2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeTerm2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeTerm2D_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeTerm2D_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeModulus2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeModulus2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeModulus2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.dualRungeModulus2D_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.tendsto_dualRungeModulus2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.tendsto_dualRungeModulus2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_integral_mul_weakSol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_integral_mul_weakSol_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.noisyDualRungeModulus2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.noisyDualRungeModulus2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.noisyDualRunge2D_of_isBddc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.noisyDualRunge2D_of_isBddc

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.tendsto_noisyDualRungeModulus2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.tendsto_noisyDualRungeModulus2D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.noisyPairingBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.noisyPairingBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_integral_sub_mul_mul_le_of_noisy_farField_weakSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.norm_integral_sub_mul_mul_le_of_noisy_farField_weakSol

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.tendsto_noisyPairingBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.tendsto_noisyPairingBound

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₁2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₁2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₂2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D.shellM₂2D_le_elem
