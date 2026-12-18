/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D`

Axiom hygiene checks for the fixed-cut dual Runge step of the noisy plane-wave stability line (R4b).
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyDualRungeRate3D

open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.shellP_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellP_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.shellQ_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellQ_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.cutExponent_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutExponent_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.one_le_cutGrowth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_cutGrowth

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.rpow_le_one_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_le_one_add

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.dualRungeTerm_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualRungeTerm_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.rpow_half_eq_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_half_eq_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.eLpNorm_comp_boxToTorus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_comp_boxToTorus_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.eLpNorm_cgoWaveR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_cgoWaveR_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.integral_norm_cgoWaveR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_cgoWaveR_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.norm_im_cgoVec2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_im_cgoVec2

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.norm_im_cgoVec1Neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_im_cgoVec1Neg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.cgoBeta_le_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoBeta_le_add

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.norm_cgoRemainderG_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoRemainderG_le_one

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.shellWaveConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shellWaveConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.boxWaveConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxWaveConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.two_mul_shellRadius_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_shellRadius_lt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.cutoffShell_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffShell_subset

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.cgoShellMass_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoShellMass_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.eLpNorm_cgoWaveR_X_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_cgoWaveR_X_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.cutTerm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutTerm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.cutTerm_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutTerm_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.dualRungeModulus_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualRungeModulus_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.composed_noisyDualRungeModulus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms composed_noisyDualRungeModulus_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.composedModulus_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms composedModulus_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.composedModulus_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms composedModulus_mono

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.exists_cut_tail_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cut_tail_lt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.exists_rpow_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_rpow_lt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.exists_cuts_composedModulus_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cuts_composedModulus_lt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.norm_sub_le_log_of_noisy_farField_fixedCuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_log_of_noisy_farField_fixedCuts

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.exists_noisy_parameters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_noisy_parameters

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D.exists_noisy_farField_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_noisy_farField_stability

end MathlibExtTest.Analysis.Scattering.NoisyDualRungeRate3D
