/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyDualRunge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyDualRunge3D`

Axiom hygiene checks for the noisy dual Runge identity, bound and modulus (noisy dual
Runge, steps R3b and R3c).
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyDualRunge3D

open MathlibExt.Analysis.Scattering.NoisyDualRunge3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.cutoff_test_identity_volumeRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_test_identity_volumeRaw

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.integrable_of_bound_closedBall'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bound_closedBall'

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.integrableOn_cgoWaveR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_cgoWaveR

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.integrable_mul_cgoWaveR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_cgoWaveR

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.integral_mul_cgoWaveR_eq_of_testIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoWaveR_eq_of_testIdentity

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.aestronglyMeasurable_cutoffCommutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_cutoffCommutator

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.admissible_default' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms admissible_default

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.integral_mul_cgoWaveR_eq_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_cgoWaveR_eq_commutator

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.measurableSet_cutoffShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_cutoffShell

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.norm_integral_mul_cgoWaveR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_mul_cgoWaveR_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.integral_norm_transposeSource_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_transposeSource_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.stripWidth_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stripWidth_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.valueIntegral_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms valueIntegral_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.gradientIntegral_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradientIntegral_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.farFieldShellBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldShellBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.farFieldShellBound_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldShellBound_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.dualRungeTerm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualRungeTerm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.dualRungeModulus_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualRungeModulus_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.dualRungeModulus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualRungeModulus_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.tendsto_dualRungeModulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dualRungeModulus

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.dualRungeTerm_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualRungeTerm_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellGap_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellGap_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.contDiff_shellCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_shellCutoff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellCutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellCutoff_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.shellCutoff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellCutoff_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.hasCompactSupport_shellCutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_shellCutoff

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.norm_fderiv_shellCutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_shellCutoff_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.norm_laplacian_shellCutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_laplacian_shellCutoff_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.sourceMassConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sourceMassConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.cgoShellMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoShellMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.noisyDualRunge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyDualRunge

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRunge3D.tendsto_noisyDualRungeModulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_noisyDualRungeModulus

end MathlibExtTest.Analysis.Scattering.NoisyDualRunge3D
