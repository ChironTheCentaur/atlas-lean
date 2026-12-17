/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D

/-!
# Stratified Internal-Wave Tomography in 3D: API Checks

Verifies that every theorem of `MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D` depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.StratifiedInternalWaveTomography3D

open MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.hasDerivAt_affine_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_affine_wave

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.phase_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_update

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.phase_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phase_time

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.dx_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dx_wave

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.dt_wave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dt_wave

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.wave_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wave_zero

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.boussinesq_wave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boussinesq_wave_iff

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.ksq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksq_eq

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.ksq_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksq_pos

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.buoyancy_mul_dispersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms buoyancy_mul_dispersion

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.exists_nontrivial_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nontrivial_iff

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.omega_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omega_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.khsq_le_ksq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms khsq_le_ksq

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.omega_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omega_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.omega_sq_eq_N_sq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omega_sq_eq_N_sq_iff

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.no_wave_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_wave_above

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.khsq_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms khsq_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.recover_N_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_N_sq

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.recover_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_N

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.N_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms N_unique

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.polarSystem_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarSystem_neg

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.vortical_mode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vortical_mode

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.dispersion_iff_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersion_iff_cone

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.recover_N_sq_of_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recover_N_sq_of_cone

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.omegaFn_dispersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omegaFn_dispersion

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.omegaFn_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms omegaFn_smul

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.hasDerivAt_ratio_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_ratio_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.update_khsq_ksq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms update_khsq_ksq

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.hasDerivAt_omegaFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_omegaFn

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.groupVel_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms groupVel_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.groupVel_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms groupVel_norm_sq

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.dispersion_iff_vert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersion_iff_vert

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.vert_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vert_pos_iff

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.exists_turning_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_turning_depth

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.turning_depth_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms turning_depth_unique

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.profile_eq_of_turning_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profile_eq_of_turning_depth

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.profile_eq_of_turning_sets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms profile_eq_of_turning_sets

/--
info: 'MathlibExt.Analysis.Scattering.StratifiedInternalWaveTomography3D.stratified_internal_wave_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stratified_internal_wave_tomography

end MathlibExtTest.Analysis.Scattering.StratifiedInternalWaveTomography3D
