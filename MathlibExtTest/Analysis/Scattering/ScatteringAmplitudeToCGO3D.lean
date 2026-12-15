/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D`

Axiom hygiene and regression checks for the physical real-sphere far-field amplitude to
complex-angle CGO inversion bridge in 3D.
-/

namespace MathlibExtTest.Analysis.Scattering.ScatteringAmplitudeToCGO3D

open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.farFieldComplexExt3D_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldComplexExt3D_real

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.norm_farFieldComplexExt3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldComplexExt3D_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.differentiable_farFieldComplexExt3D_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_farFieldComplexExt3D_comp

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.sphereComplexMap_cgoAngles_eq_inv_cgoVec1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereComplexMap_cgoAngles_eq_inv_cgoVec1

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.farFieldComplexExt3D_eq_of_eq_on_real_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldComplexExt3D_eq_of_eq_on_real_patch

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.physical_farField_cgo_global_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_farField_cgo_global_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.farField_noisy_continuation_to_alessandrini_L2_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farField_noisy_continuation_to_alessandrini_L2_3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.helmholtz_herglotzWave3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_herglotzWave3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D.physical_farField_to_cgo_inversion_capstone_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_farField_to_cgo_inversion_capstone_3D

end MathlibExtTest.Analysis.Scattering.ScatteringAmplitudeToCGO3D
