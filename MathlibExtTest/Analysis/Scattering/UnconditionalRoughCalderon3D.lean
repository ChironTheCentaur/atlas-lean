/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D

set_option autoImplicit false

/-! # Axiom verification tests for `UnconditionalRoughCalderon3D` (AH56) -/

open MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.hasEqualWeakH1AnisoDtN_extend_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasEqualWeakH1AnisoDtN_extend_domain

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.iso_bdry_value_determination_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iso_bdry_value_determination_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.iso_bdry_normal_deriv_bottom_face_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iso_bdry_normal_deriv_bottom_face_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.iso_bdry_fderiv_determination_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iso_bdry_fderiv_determination_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_rough_c1_alpha_calderon_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unconditional_rough_c1_alpha_calderon_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_c2_calderon_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unconditional_c2_calderon_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_calderon_3D_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unconditional_calderon_3D_nonvacuous

/--
info: 'MathlibExt.Analysis.Scattering.UnconditionalRoughCalderon3D.unconditional_rough_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unconditional_rough_calderon_3D_capstone
