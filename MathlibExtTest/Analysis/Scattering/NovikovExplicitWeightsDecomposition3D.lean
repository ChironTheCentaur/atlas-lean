/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D

open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.farFieldData_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.exists_exact_farFieldSum_of_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_exact_farFieldSum_of_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.cgoVec1Neg_im_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoVec1Neg_im_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.cgoVec2_im_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoVec2_im_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.sub_cgoPlaneWaveL2_ae_novikovQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_cgoPlaneWaveL2_ae_novikovQ

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.cgoScatteringTransform_eq_planeWavePart_add_correction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoScatteringTransform_eq_planeWavePart_add_correction

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.tendsto_explicitCGOFarFieldSum_cgoTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_explicitCGOFarFieldSum_cgoTransform

/--
info: 'MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D.physical_diffraction_tomography_explicitWeights_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_explicitWeights_3D

end MathlibExtTest.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
