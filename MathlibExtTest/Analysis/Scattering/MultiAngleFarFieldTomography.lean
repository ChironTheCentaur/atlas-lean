/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-!
# Multi-Angle Far-Field 3D Helmholtz Diffraction Tomography & Sommerfeld Radiation: API Checks

Verifies the headline theorems of
`MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography` and confirms they depend only on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.MultiAngleFarFieldTomography

open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.norm_helmholtzVolumeRaw_sub_farField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_helmholtzVolumeRaw_sub_farField_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.tendsto_farFieldAmplitude3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_farFieldAmplitude3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.hasDerivAt_helmholtzVolumeRaw_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_helmholtzVolumeRaw_radial

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.norm_radialDeriv_sub_ik_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_radialDeriv_sub_ik_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.tendsto_sommerfeld_radiation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sommerfeld_radiation_3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.norm_spectralFusionCLM_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralFusionCLM_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.spectralFusionCLM_apply_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralFusionCLM_apply_masked

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.multiAngle_helmholtz3D_closedForm_of_jointContraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_closedForm_of_jointContraction

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.multiAngle_helmholtz3D_closedForm_superResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_helmholtz3D_closedForm_superResolution

/--
info: 'MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography.exists_nonvacuous_twoView_blindCone_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonvacuous_twoView_blindCone_recovery

end MathlibExtTest.Analysis.Scattering.MultiAngleFarFieldTomography
