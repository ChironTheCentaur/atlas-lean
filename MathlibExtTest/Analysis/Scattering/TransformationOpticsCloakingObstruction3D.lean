/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TransformationOpticsCloakingObstruction3D

/-!
# Axiom-Hygiene Tests for `TransformationOpticsCloakingObstruction3D`

Verifies that every theorem of the transformation-optics cloaking module (Track AA, rung AA2)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.TransformationOpticsCloakingObstruction3D

open TransformationOpticsCloaking

/--
info: 'TransformationOpticsCloaking.pushMat_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pushMat_inner

/--
info: 'TransformationOpticsCloaking.gradient_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gradient_comp

/--
info: 'TransformationOpticsCloaking.formDensity_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms formDensity_push

/--
info: 'TransformationOpticsCloaking.form_push_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms form_push_image

/--
info: 'TransformationOpticsCloaking.Diffeo1.det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.det_ne_zero

/--
info: 'TransformationOpticsCloaking.Diffeo1.continuous_toEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.continuous_toEquiv

/--
info: 'TransformationOpticsCloaking.Diffeo1.continuous_toEquiv_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.continuous_toEquiv_symm

/--
info: 'TransformationOpticsCloaking.Diffeo1.differentiable_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.differentiable_comp

/--
info: 'TransformationOpticsCloaking.Diffeo1.differentiable_comp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.differentiable_comp_symm

/--
info: 'TransformationOpticsCloaking.Diffeo1.form_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.form_push

/--
info: 'TransformationOpticsCloaking.Diffeo1.D_eq_id_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.D_eq_id_of_not_mem

/--
info: 'TransformationOpticsCloaking.Diffeo1.symm_eq_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.symm_eq_of_not_mem

/--
info: 'TransformationOpticsCloaking.Diffeo1.pushA_eq_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.pushA_eq_of_not_mem

/--
info: 'TransformationOpticsCloaking.Diffeo1.pushq_eq_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.pushq_eq_of_not_mem

/--
info: 'TransformationOpticsCloaking.Diffeo1.image_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.image_eq_of_subset

/--
info: 'TransformationOpticsCloaking.Diffeo1.preimage_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.preimage_eq_of_subset

/--
info: 'TransformationOpticsCloaking.Diffeo1.isTest_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.isTest_comp

/--
info: 'TransformationOpticsCloaking.Diffeo1.isTest_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.isTest_comp_symm

/--
info: 'TransformationOpticsCloaking.Diffeo1.isWeakSol_push_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.isWeakSol_push_iff

/--
info: 'TransformationOpticsCloaking.Diffeo1.restrict_comp_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.restrict_comp_symm

/--
info: 'TransformationOpticsCloaking.Diffeo1.restrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.restrict_comp

/--
info: 'TransformationOpticsCloaking.Diffeo1.exteriorData_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.exteriorData_push

/--
info: 'TransformationOpticsCloaking.Diffeo1.dtnData_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Diffeo1.dtnData_push

/--
info: 'TransformationOpticsCloaking.lam_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lam_ge

/--
info: 'TransformationOpticsCloaking.lam_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lam_pos

/--
info: 'TransformationOpticsCloaking.lam_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lam_zero

/--
info: 'TransformationOpticsCloaking.lam_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lam_eq_one

/--
info: 'TransformationOpticsCloaking.lam_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lam_mono

/--
info: 'TransformationOpticsCloaking.lamD_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lamD_nonneg

/--
info: 'TransformationOpticsCloaking.hasDerivAt_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_lam

/--
info: 'TransformationOpticsCloaking.hasFDerivAt_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_radialMap

/--
info: 'TransformationOpticsCloaking.radialD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialD_apply

/--
info: 'TransformationOpticsCloaking.inner_radialD_self_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inner_radialD_self_ge

/--
info: 'TransformationOpticsCloaking.radialD_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialD_injective

/--
info: 'TransformationOpticsCloaking.coe_radialDEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coe_radialDEquiv

/--
info: 'TransformationOpticsCloaking.profile_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profile_strictMono

/--
info: 'TransformationOpticsCloaking.profile_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profile_eq_self

/--
info: 'TransformationOpticsCloaking.continuous_lam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lam

/--
info: 'TransformationOpticsCloaking.continuous_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuous_profile

/--
info: 'TransformationOpticsCloaking.profile_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profile_surjective

/--
info: 'TransformationOpticsCloaking.profile_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profile_zero

/--
info: 'TransformationOpticsCloaking.radialMap_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialMap_eq_self

/--
info: 'TransformationOpticsCloaking.profileIso_symm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profileIso_symm_zero

/--
info: 'TransformationOpticsCloaking.profileIso_symm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profileIso_symm_nonneg

/--
info: 'TransformationOpticsCloaking.profileIso_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms profileIso_apply

/--
info: 'TransformationOpticsCloaking.norm_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_radialMap

/--
info: 'TransformationOpticsCloaking.norm_radialInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_radialInv

/--
info: 'TransformationOpticsCloaking.radialInv_radialMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialInv_radialMap

/--
info: 'TransformationOpticsCloaking.radialMap_radialInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialMap_radialInv

/--
info: 'TransformationOpticsCloaking.continuous_radialInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuous_radialInv

/--
info: 'TransformationOpticsCloaking.hasFDerivAt_radialInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_radialInv

/--
info: 'TransformationOpticsCloaking.radialDiffeo_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialDiffeo_apply

/--
info: 'TransformationOpticsCloaking.radialDiffeo_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialDiffeo_fix

/--
info: 'TransformationOpticsCloaking.radialDiffeo_symm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialDiffeo_symm_zero

/--
info: 'TransformationOpticsCloaking.radialD_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialD_zero

/--
info: 'TransformationOpticsCloaking.det_radialD_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms det_radialD_zero

/--
info: 'TransformationOpticsCloaking.adjoint_smul_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_smul_id

/--
info: 'TransformationOpticsCloaking.cloakQ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloakQ_zero

/--
info: 'TransformationOpticsCloaking.inner_cloakA_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms inner_cloakA_zero

/--
info: 'TransformationOpticsCloaking.cloakQ_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloakQ_ne

/--
info: 'TransformationOpticsCloaking.cloakA_ne_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloakA_ne_three

/--
info: 'TransformationOpticsCloaking.adjoint_radialD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_radialD

/--
info: 'TransformationOpticsCloaking.exists_lamD_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_lamD_pos

/--
info: 'TransformationOpticsCloaking.cloakA_not_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloakA_not_isotropic

/--
info: 'TransformationOpticsCloaking.radialMap_zero_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms radialMap_zero_eps

/--
info: 'TransformationOpticsCloaking.cloak_eq_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloak_eq_of_not_mem

/--
info: 'TransformationOpticsCloaking.cloak_exteriorData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloak_exteriorData

/--
info: 'TransformationOpticsCloaking.cloak_dtnData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloak_dtnData

/--
info: 'TransformationOpticsCloaking.cloaking_obstruction_3D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cloaking_obstruction_3D

end MathlibExtTest.Analysis.Scattering.TransformationOpticsCloakingObstruction3D
