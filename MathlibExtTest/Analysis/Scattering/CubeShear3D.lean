/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeShear3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CubeShear3D

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_apply_zero

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_apply_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_apply_two

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_apply_one

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_cw_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_cw_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.mul_le_one_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_le_one_of

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_cw_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_cw_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_cw_mul3_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_cw_mul3_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_psi_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_psi_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.continuous_cw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_cw

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.cw_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cw_half

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.cw_neg_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cw_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_cw_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_cw_sub

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.lineMap_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lineMap_strictMono

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.lineMap_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lineMap_half

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.lineMap_neg_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lineMap_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.continuous_lineMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_lineMap

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_lineMap_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_lineMap_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.lineMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lineMap_surjective

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_shearInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_shearInv

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shearInv_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shearInv_shear

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.mem_closure_openCube_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_closure_openCube_iff

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_lineMap_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_lineMap_le_iff

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_lineMap_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_lineMap_lt_iff

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_mem_closure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_mem_closure_iff

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_mem_openCube_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_mem_openCube_iff

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.hasDerivAt_cw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_cw

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.abs_cwd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_cwd_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.contDiff_cw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_cw

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.contDiff_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_coord

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.contDiff_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_psi

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.contDiff_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_shear

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.analyticAt_cw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_cw

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.analyticAt_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_coord

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.analyticAt_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticAt_psi

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.analyticOnNhd_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_shear

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.fderiv_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_psi

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.fderiv_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_shear

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.fderiv_shear_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_shear_zero

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.fderiv_shear_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_shear_two

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.fderiv_shear_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_shear_one

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.stretch_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stretch_pos

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.injective_fderiv_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injective_fderiv_shear

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.cw_faceSign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cw_faceSign

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.psi_eq_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psi_eq_zero_of

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_eq_self_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_eq_self_of

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_eq_self_of_bottom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_eq_self_of_bottom

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_eq_self_of_openFace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_eq_self_of_openFace

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_eq_self_of_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_eq_self_of_frontier

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.shear_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shear_face

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.norm_shear_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_shear_le

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.norm_le_norm_shear_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_le_norm_shear_add

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.contDiff_shearInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_shearInv

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.image_shear_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms image_shear_closure

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.analyticOnNhd_pbMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_pbMetric

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.facePt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms facePt_mem

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.pbMetric_shear_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pbMetric_shear_ne

/--
info: 'MathlibExt.Analysis.Scattering.CubeShear3D.coe_shearHomeo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coe_shearHomeo
