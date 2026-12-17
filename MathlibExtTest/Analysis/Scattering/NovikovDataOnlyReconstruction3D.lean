/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovDataOnlyReconstruction3D

open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.qErr_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qErr_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.tendsto_qErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_qErr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.cgoPlaneWaveL2_eq_planeWaveL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoPlaneWaveL2_eq_planeWaveL2

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.norm_cgoPlaneWaveL2_sub_qHerglotzL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWaveL2_sub_qHerglotzL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.qHerglotz_pairing_eq_dataSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qHerglotz_pairing_eq_dataSum

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.tendsto_dataSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_dataSum

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataPair_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataPair_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.cdot_negVec_faceVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdot_negVec_faceVec

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataA₀_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataA₀_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataB_farFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataB_farFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.solveCGO_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solveCGO_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataCGO_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataCGO_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.norm_dataCGO_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataCGO_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.tendsto_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_rate

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.qDir_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qDir_unit

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataSum_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataSum_congr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataPair_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataPair_congr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataCGO_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataCGO_congr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.dataReconstruction_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataReconstruction_congr

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D.physical_diffraction_tomography_dataOnly_sphere_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_sphere_3D

end MathlibExtTest.Analysis.Scattering.NovikovDataOnlyReconstruction3D
