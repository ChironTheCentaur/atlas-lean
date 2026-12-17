/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D`

Axiom hygiene checks for the explicit noisy-stability rate (rung R6a, capstone clause 7).
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyStabilityExplicitRate3D

open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.one_add_cutAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_add_cutAt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.le_cutAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_cutAt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.stripWidth_cutAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stripWidth_cutAt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.cutGrowth_cutAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutGrowth_cutAt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.tail_cutAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tail_cutAt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.le_div_stripWidth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_div_stripWidth

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.cutTerm_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutTerm_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.stepConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.composedModulus_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms composedModulus_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.cutScale_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutScale_spec

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.levelT_rpow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms levelT_rpow_neg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.eventually_mul_exp_rpow_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_mul_exp_rpow_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.eventually_rate_conditions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_rate_conditions

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.classSourceMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms classSourceMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.sourceMassConst_le_classSourceMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sourceMassConst_le_classSourceMass

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.toReal_eLpNorm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_eLpNorm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.cutDecay_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutDecay_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.tendsto_log_dataLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_log_dataLevel

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.norm_sub_le_rate_of_noisy_farField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.noisyPlaneWaveStabilityRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyPlaneWaveStabilityRate

/--
info: 'MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D.physical_diffraction_tomography_3D_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_rate

end MathlibExtTest.Analysis.Scattering.NoisyStabilityExplicitRate3D
