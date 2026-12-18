/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.NovikovDataOnlyActiveAndL23D

open MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_hEquation_3D_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_hEquation_3D_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.dataCGO_eq_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataCGO_eq_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.norm_dataCGO_sub_fourier_le_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dataCGO_sub_fourier_le_of_isUnit

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.rate_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.threshold_lt_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threshold_lt_of_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_active_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_active_sphere_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_active_sphere_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_generic_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_generic_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_uniformBand_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.norm_lInfToSupportedL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lInfToSupportedL2_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_uniformBand_LInf_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.farFieldData_eq_l2FarFieldData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_eq_l2FarFieldData

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.ae_eq_zero_off' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_off

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.exists_lInf_eq_of_ae_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_lInf_eq_of_ae_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.fourier_contrastExt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_contrastExt_eq

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_L2_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_generic_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_L2_generic_3D

/--
info: 'MathlibExt.Analysis.Scattering.NovikovDataOnlyActiveAndL23D.physical_diffraction_tomography_dataOnly_L2_uniformBand_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms physical_diffraction_tomography_dataOnly_L2_uniformBand_3D

end MathlibExtTest.Analysis.Scattering.NovikovDataOnlyActiveAndL23D
