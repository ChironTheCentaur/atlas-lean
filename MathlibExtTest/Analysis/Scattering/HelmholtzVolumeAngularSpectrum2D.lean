/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D

/-!
# Angular spectrum of a 2D volume potential and near-field bound: API checks

Every theorem of `HelmholtzVolumeAngularSpectrum2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.eq_pt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.eq_pt

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.green2D_eq_integral_angularSpectrum02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.green2D_eq_integral_angularSpectrum02

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.helmholtzBound2D_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.helmholtzBound2D_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.volumePotential2D_eq_integral_spectralFactor2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.volumePotential2D_eq_integral_spectralFactor2D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.norm_spectralFactor2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.norm_spectralFactor2D_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.helmholtzBound2D_le_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.helmholtzBound2D_le_tail

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.norm_volumePotential2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D.norm_volumePotential2D_le
