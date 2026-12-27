/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D

/-!
# Tests and axiom guards for `IsakovFlatFaceReflection3D` (AH15)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.reflectLin_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflectLin_apply

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.reflectPlane_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflectPlane_involutive

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.laplacian_comp_reflectPlane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_comp_reflectPlane

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.fderiv_oddReflect_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_oddReflect_normal

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.fderiv_evenReflect_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_evenReflect_normal

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.helmholtz_oddReflection_negHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_oddReflection_negHalf

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.helmholtz_evenReflection_negHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_evenReflection_negHalf

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.isakov_flat_face_no_C2_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_flat_face_no_C2_vanishing

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.cdotND_cornerCgoVec_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdotND_cornerCgoVec_self

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.helmholtz_cornerCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_cornerCgoWave

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.integral_Ioi_mul_exp_neg_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_mul_exp_neg_mul

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.integral_octant3D_cornerCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_octant3D_cornerCgoWave

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.norm_integral_octant3D_cornerCgoWave_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_octant3D_cornerCgoWave_ge

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.integral_octant3D_norm_linear_cornerCgoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_octant3D_norm_linear_cornerCgoWave

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.integral_octant3D_diff_cornerCube_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_octant3D_diff_cornerCube_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.norm_integral_corner_cgo_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_corner_cgo_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.corner_boxBoundaryFlux_lower_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_boxBoundaryFlux_lower_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.corner_farField_ne_zero_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_farField_ne_zero_3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D.isakov_flat_face_reflection_and_corner_scattering_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_flat_face_reflection_and_corner_scattering_3D_capstone
