/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D`

Axiom hygiene checks for the quantitative complex-angle continuation of the far field
(far-to-near-field estimate, step R2a).
-/

namespace MathlibExtTest.Analysis.Scattering.QuantitativeFarFieldContinuation3D

open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_le_of_real_line_of_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_real_line_of_strip

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_cexp_mul_I_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_mul_I_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_cexp_neg_mul_I_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cexp_neg_mul_I_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_csin_le_exp_abs_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_csin_le_exp_abs_im

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_ccos_le_exp_abs_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_ccos_le_exp_abs_im

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_im_sphereComplexMap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_im_sphereComplexMap_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.differentiable_sphereCoords_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_sphereCoords_snd

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.differentiable_sphereCoords_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_sphereCoords_fst

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_le_of_sphere_of_paleyWiener' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_sphere_of_paleyWiener

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_farFieldComplexExt3D_sphereComplexMap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldComplexExt3D_sphereComplexMap_le

/--
info: 'MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D.norm_farFieldComplexExt3D_sub_sphereComplexMap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldComplexExt3D_sub_sphereComplexMap_le

end MathlibExtTest.Analysis.Scattering.QuantitativeFarFieldContinuation3D
