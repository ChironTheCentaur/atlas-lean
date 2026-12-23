/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D.fibreDegreeLE_two_tensorDatum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreDegreeLE_two_tensorDatum

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D.degree_le_one_of_xray_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_le_one_of_xray_tensor

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D.degree_le_one_of_xray_tensor_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_le_one_of_xray_tensor_tilt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D.degree_le_one_of_xray_tensor_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_le_one_of_xray_tensor_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedTensorTomographyWiring3D.degree_le_one_of_xray_tensor_tilt_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms degree_le_one_of_xray_tensor_tilt_fibreProj
