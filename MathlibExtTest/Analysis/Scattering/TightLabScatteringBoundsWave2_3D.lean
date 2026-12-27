/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D

/-!
# Tests and axiom guards for `TightLabScatteringBoundsWave2_3D` (AH10)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.norm_totalField_lInf_le_schur' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField_lInf_le_schur

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.norm_totalField_sub_lInf_le_schur' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_totalField_sub_lInf_le_schur

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.norm_farField_sub_born_sub_le_schur' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farField_sub_born_sub_le_schur

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.schur_highFreq_born_sobolev_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schur_highFreq_born_sobolev_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.damped_L2_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms damped_L2_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.isUnit_and_norm_lsResolvent_le_tight_damped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_lsResolvent_le_tight_damped

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.isUnit_and_norm_lsResolvent_le_tight_nearDamped_wave2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_and_norm_lsResolvent_le_tight_nearDamped_wave2

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.measurable_ewaldDirPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_ewaldDirPair

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.norm_spectralProj_le_of_fourier_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralProj_le_of_fourier_L2

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.norm_spectralProj_band_le_rms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralProj_band_le_rms

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.tight_L2_avg_highFreq_born_sobolev_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_L2_avg_highFreq_born_sobolev_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.wave2_benchmark_damped_k10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wave2_benchmark_damped_k10

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.wave2_benchmark_damped_k20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wave2_benchmark_damped_k20

/--
info: 'MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D.tight_lab_scattering_wave2_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_lab_scattering_wave2_3D_capstone
