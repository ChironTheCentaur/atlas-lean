/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D`

Axiom hygiene checks for the plane-wave far-field to CGO data step (Ramm–Novikov orthogonality,
closure extension, and Property C conditional uniqueness) in 3D.
-/

namespace MathlibExtTest.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D

open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.integral_norm_dampedAbsorptionGreen3D_mul_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_dampedAbsorptionGreen3D_mul_le_two

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.integral_dampedAbsorptionVolumeRaw_symm_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_dampedAbsorptionVolumeRaw_symm_two

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.integrable_lInf_mul_eta_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_lInf_mul_eta_mul

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.integrable_dampedAbsorptionVolumeRaw_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_dampedAbsorptionVolumeRaw_mul

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.integral_mul_sub_contrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_sub_contrast

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.planeWave_two_contrast_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_two_contrast_identity

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.totalField_ls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalField_ls

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.farField_two_contrast_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_two_contrast_identity

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.planeWave_orthogonality_of_farField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_orthogonality_of_farField_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.norm_integral_lInf_mul_eta_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_lInf_mul_eta_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.contrastPairing_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastPairing_apply

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.bilin_eq_zero_on_closure_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bilin_eq_zero_on_closure_span

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.herglotzWaveLInf_mem_planeWaveClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotzWaveLInf_mem_planeWaveClosure

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.orthogonality_on_planeWaveClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonality_on_planeWaveClosure

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.planeWave_farField_uniqueness_of_propertyC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_uniqueness_of_propertyC

/--
info: 'MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D.planeWave_farField_determines_cgo_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_farField_determines_cgo_data

end MathlibExtTest.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
