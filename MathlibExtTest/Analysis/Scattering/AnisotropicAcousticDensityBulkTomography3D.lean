/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D

/-!
# Anisotropic Acoustic Density + Bulk Tomography (3D): API Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D

open MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.farField_acousticBornSource_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_acousticBornSource_eq

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.inner_eq_of_momentumTransfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_of_momentumTransfer

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.normalizedDatum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalizedDatum_eq

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.sameFrequency_data_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sameFrequency_data_eq

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.decouple_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decouple_solves

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.angleCos_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angleCos_sub

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.angleCos_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angleCos_ne

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.dualFrequency_exact_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualFrequency_exact_decoupling

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.dualFrequency_noisy_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualFrequency_noisy_decoupling

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.canonical_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_decoupling

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.canonical_noisy_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_noisy_decoupling

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.anglePair_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anglePair_spec

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.recovered_spectra_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recovered_spectra_eq

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.acoustic_reconstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acoustic_reconstruction

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.acoustic_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acoustic_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.bumpSchwartz_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bumpSchwartz_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D.acoustic_density_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms acoustic_density_witness

end MathlibExtTest.Analysis.Scattering.AnisotropicAcousticDensityBulkTomography3D
