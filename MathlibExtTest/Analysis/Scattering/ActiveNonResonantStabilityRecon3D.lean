/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.ActiveNonResonantStabilityRecon3D

open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_sub_le_log_of_noisy_farField_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_log_of_noisy_farField_active

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_sub_le_log_of_noisy_farField_fixedCuts_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_log_of_noisy_farField_fixedCuts_active

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_sub_le_rate_of_noisy_farField_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_active

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.resolventSlope_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolventSlope_pos

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.resolventSlope_mul_le_explicitResolventBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolventSlope_mul_le_explicitResolventBound

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.le_massOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_massOf

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.massOf_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms massOf_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.le_explicitResolventBound_massOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_explicitResolventBound_massOf

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_physTotalCLM_le_physTotalBoundOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalCLM_le_physTotalBoundOf

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_dataReconOf_sub_fourier_le_omegaOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataReconOf_sub_fourier_le_omegaOf

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dataOnly_active_3D

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.isUnit_sub_and_norm_inverse_le_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_sub_and_norm_inverse_le_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.contrastLip_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastLip_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_helmholtzVolumeBilin_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.resolventNorm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolventNorm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.contrastRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.ballMass_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ballMass_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_le_ballMass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_ballMass

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.isUnit_and_norm_lsResolvent_le_of_norm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_lsResolvent_le_of_norm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.eventually_isUnit_and_norm_lsResolvent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_isUnit_and_norm_lsResolvent_le

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.isUnit_of_not_mem_realResonanceSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_of_not_mem_realResonanceSet

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.noisy_stability_active_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_stability_active_ball

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.noisy_dataOnly_active_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dataOnly_active_ball

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.dampedResolventBound_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedResolventBound_eq

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.two_le_dampedResolventBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_le_dampedResolventBound

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.one_le_dampedResolventBound_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_dampedResolventBound_mul

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.inv_dampedResolventBound_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_dampedResolventBound_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.isUnit_and_norm_lsResolvent_le_damped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_lsResolvent_le_damped

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.norm_sub_le_rate_of_noisy_farField_damped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_damped

/--
info: 'MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D.noisy_dataOnly_damped_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dataOnly_damped_3D


end MathlibExtTest.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
