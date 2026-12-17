/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PassiveResolventBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PassiveResolventBound3D`

Axiom hygiene checks for the uniform resolvent bound over passive contrasts (rung R6b, capstone
clause 8).
-/

namespace MathlibExtTest.Analysis.Scattering.PassiveResolventBound3D

open MathlibExt.Analysis.Scattering.PassiveResolventBound3D

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.exists_weak_subseq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_weak_subseq

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.eq_of_weak_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_weak_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.weak_tendsto_of_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_tendsto_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.weak_tendsto_add_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_tendsto_add_null

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.weak_tendsto_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_tendsto_map

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.mem_of_weak_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_of_weak_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.smul_mem_coneSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_mem_coneSet

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.convex_coneSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convex_coneSet

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.isClosed_coneSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_coneSet

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.exists_of_mem_coneSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_of_mem_coneSet

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.norm_smul_le_of_inClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_le_of_inClass

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.norm_inverse_le_of_lowerBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inverse_le_of_lowerBound

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.exists_lowerBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lowerBound

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.isFiniteMeasure_volX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFiniteMeasure_volX

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.isCompactOperator_potL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCompactOperator_potL2

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.mulOp_potOp_eq_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_potOp_eq_smul

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.eq_zero_of_smul_potL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_smul_potL2

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.exists_lowerBound_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lowerBound_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.exists_resolvent_bound_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_resolvent_bound_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.norm_sub_le_rate_of_noisy_farField_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_passive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.noisyPlaneWaveStabilityRatePassive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyPlaneWaveStabilityRatePassive

/--
info: 'MathlibExt.Analysis.Scattering.PassiveResolventBound3D.physical_diffraction_tomography_3D_rate_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_3D_rate_passive

end MathlibExtTest.Analysis.Scattering.PassiveResolventBound3D
