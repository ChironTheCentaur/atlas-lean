/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NoisyDataOnlyActiveBand3D

open MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D


/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.lowerConst_le_one_fifth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lowerConst_le_one_fifth

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.isUnit_of_norm_le_four_fifths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_of_norm_le_four_fifths

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_lsResolvent_le_explicit_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsResolvent_le_explicit_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_physTotalCLM_le_of_lsResolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_physTotalCLM_le_of_lsResolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_cgoTransform_sub_le_of_truncHEquation_explicit_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoTransform_sub_le_of_truncHEquation_explicit_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_noisyPair_sub_le_noiseErr_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noisyPair_sub_le_noiseErr_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.noisyAdmissible_hSol_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisyAdmissible_hSol_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_uncond_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_uncond_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omegaSX_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_omegaSX_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_of_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_omega_of_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.activeNoisyBandRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms activeNoisyBandRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.sq_mul_lt_four_fifths_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_lt_four_fifths_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_helmholtzVolumeBilin_le_of_activeBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeBilin_le_of_activeBand

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.norm_dataRecon_sub_fourier_le_omega_activeBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataRecon_sub_fourier_le_omega_activeBand

/--
info: 'MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D.noisy_dataOnly_activeBand_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_dataOnly_activeBand_3D

end MathlibExtTest.Analysis.Scattering.NoisyDataOnlyActiveBand3D
