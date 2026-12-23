/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.contDiff_evenReflNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_evenReflNeg

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.fderiv_evenReflNeg_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_evenReflNeg_tangent

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.contDiff_wedgeReflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_wedgeReflect

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.contDiff_cornerReflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cornerReflect

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.cornerReflect_reflNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cornerReflect_reflNeg

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedgeReflect_reflNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedgeReflect_reflNeg

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.tsupport_cornerReflect_sub_one_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_cornerReflect_sub_one_subset

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.tsupport_wedgeReflect_sub_one_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_wedgeReflect_sub_one_subset

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.cornerOdd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cornerOdd_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.weakAnisoDtNPairing_cornerOdd_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakAnisoDtNPairing_cornerOdd_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.corner_peaked_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_peaked_witness

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.inner_sub_inner_reflNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_sub_inner_reflNeg

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedge_bounded_direction_on_edge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedge_bounded_direction_on_edge

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.corner_bounded_direction_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_bounded_direction_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedge_frequency_on_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedge_frequency_on_plane

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.norm_reflNeg_sub_wedgePole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_reflNeg_sub_wedgePole

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.ksuWedgeLogWeight_reflNeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksuWedgeLogWeight_reflNeg

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.ksuWedgeLogWeight_reflNeg_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksuWedgeLogWeight_reflNeg_both

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.ksuPhi_reflNeg_add_wedgeShift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ksuPhi_reflNeg_add_wedgeShift

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedgePole_dist_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedgePole_dist_ge

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedgePole_face_signs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedgePole_face_signs

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedge_doubled_box_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedge_doubled_box_lift

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.isAnisoElliptic_dblMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAnisoElliptic_dblMat

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.setIntegral_dblQuad_comp_dblT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_dblQuad_comp_dblT

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.refE_half_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refE_half_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.refE_eq_four_mul_quad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refE_eq_four_mul_quad

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.four_mul_isoDtNQuad_le_dblDtNQuad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms four_mul_isoDtNQuad_le_dblDtNQuad

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.contDiff_oddExtW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_oddExtW

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.dblDtNQuad_le_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dblDtNQuad_le_flat

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.dblDtNQuad_le_four_mul_isoDtNQuad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dblDtNQuad_le_four_mul_isoDtNQuad

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.dblDtNQuad_eq_four_mul_isoDtNQuad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dblDtNQuad_eq_four_mul_isoDtNQuad

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.dblDtNPairing_eq_four_mul_isoDtNPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dblDtNPairing_eq_four_mul_isoDtNPairing

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.vanishesFive_of_dbl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishesFive_of_dbl

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.wedge_doubled_box_single_face_dtn_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedge_doubled_box_single_face_dtn_lift

/--
info: 'MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D.multiface_corner_reflection_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiface_corner_reflection_capstone
