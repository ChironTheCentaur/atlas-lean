/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D

/-!
# Tests and axiom guards for `TightLabScatteringBoundsWave3_3D` (AH16)

Verifies that every headline theorem in `TightLabScatteringBoundsWave3_3D` depends strictly on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.dualShellP_le_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualShellP_le_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.tightElemDualShellP3D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tightElemDualShellP3D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.stepBar₁_le_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepBar₁_le_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.stepBar₂_le_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stepBar₂_le_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.tightDampedStepBar₁3D_le_damped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tightDampedStepBar₁3D_le_damped

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.tightElemNoiseThreshold3D_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tightElemNoiseThreshold3D_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.elemNoiseThreshold3D_le_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elemNoiseThreshold3D_le_tight

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.norm_sub_le_rate_of_noisy_farField_tightElemThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_noisy_farField_tightElemThreshold

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.norm_sub_le_log_full3D_tight_wave3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_log_full3D_tight_wave3

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.explicitResolventBound2D_le_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms explicitResolventBound2D_le_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.tightElemResolventBound2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tightElemResolventBound2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.norm_lsResolvent2D_le_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lsResolvent2D_le_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.norm_sub_le_rate_of_caps_tightElem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_rate_of_caps_tightElem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.capSampleBudget3D_tight_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capSampleBudget3D_tight_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.norm_avgFarField_sub_le_rms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_avgFarField_sub_le_rms

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.norm_avgFarField_sub_le_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_avgFarField_sub_le_orth

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.multiFreq_ewald_band_union_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiFreq_ewald_band_union_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.wave3_benchmark_dualShellP_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wave3_benchmark_dualShellP_ratio

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.wave3_benchmark_mainCoef2D_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wave3_benchmark_mainCoef2D_ratio

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.wave3_benchmark_avgFarField_100_trials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wave3_benchmark_avgFarField_100_trials

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave3_3D.tight_lab_scattering_wave3_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_lab_scattering_wave3_3D_capstone
