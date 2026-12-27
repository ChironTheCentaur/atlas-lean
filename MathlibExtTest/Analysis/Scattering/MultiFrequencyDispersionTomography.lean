/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography

/-!
# Multi-Frequency & Dispersive Multi-Species 3D Helmholtz Tomography: API Checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography` and
confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.MultiFrequencyDispersionTomography

open MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.IsFrequencyBand.kmax_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFrequencyBand.kmax_pos

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.IsFrequencyBand.sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFrequencyBand.sq_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.IsFrequencyBand.maxWavenumber_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFrequencyBand.maxWavenumber_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.IsFrequencyBand.maxWavenumber_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFrequencyBand.maxWavenumber_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.spectralProj_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralProj_congr

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.spectralProj_comp_of_superset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralProj_comp_of_superset

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.norm_spatial_spectral_le_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatial_spectral_le_of_subset

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.norm_spatial_spectral_jointMask_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatial_spectral_jointMask_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.norm_spatial_spectral_jointMask_le_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spatial_spectral_jointMask_le_min

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.broadband_helmholtz3D_closedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms broadband_helmholtz3D_closedForm

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.broadband_helmholtz3D_doublyTruncated_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms broadband_helmholtz3D_doublyTruncated_noisy

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersiveUnmix_dispersiveMix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersiveUnmix_dispersiveMix

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersiveUnmix_inv_dispersiveMix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersiveUnmix_inv_dispersiveMix

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersiveMix_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersiveMix_injective

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersiveUnmix_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersiveUnmix_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.norm_dispersiveUnmix_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dispersiveUnmix_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.norm_dispersiveUnmix_noisy_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dispersiveUnmix_noisy_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersive_helmholtz3D_jointRecovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersive_helmholtz3D_jointRecovery

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersive_helmholtz3D_noisy_jointRecovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersive_helmholtz3D_noisy_jointRecovery

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.twoSpeciesUnmixing_mul_mixing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSpeciesUnmixing_mul_mixing

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.isFrequencyBand_twoFrequencyBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isFrequencyBand_twoFrequencyBand

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersiveMix_twoSpeciesFields_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersiveMix_twoSpeciesFields_zero

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.dispersiveMix_twoSpeciesFields_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersiveMix_twoSpeciesFields_one

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.twoSpecies_fields_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms twoSpecies_fields_spec

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.exists_twoFrequency_superEwald_setting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_twoFrequency_superEwald_setting

/--
info: 'MathlibExt.Analysis.Scattering.MultiFrequencyDispersionTomography.exists_nonvacuous_twoFrequency_twoSpecies_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonvacuous_twoFrequency_twoSpecies_recovery

end MathlibExtTest.Analysis.Scattering.MultiFrequencyDispersionTomography
