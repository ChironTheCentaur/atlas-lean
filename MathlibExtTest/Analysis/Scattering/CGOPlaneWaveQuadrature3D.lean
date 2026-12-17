/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.CGOPlaneWaveQuadrature3D

open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.inner_re_im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_re_im_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_re_sq_sub_norm_im_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_re_sq_sub_norm_im_sq

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_re_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_re_pos

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.k_le_norm_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k_le_norm_re

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.exp_cgoTau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_cgoTau

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.exp_neg_cgoTau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_neg_cgoTau

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.cgoTau_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoTau_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.cosh_cgoTau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosh_cgoTau

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.sinh_cgoTau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinh_cgoTau

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_cgoU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoU

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_cgoV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoV

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.inner_cgoU_cgoV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_cgoU_cgoV

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_quadDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_quadDir

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.inner_sq_add_inner_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_sq_add_inner_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.planeCoord_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeCoord_re

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.planeCoord_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeCoord_im

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_planeCoord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeCoord_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.re_eq_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_eq_smul

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.im_eq_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms im_eq_smul

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.I_mul_evalR_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms I_mul_evalR_eq

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.I_mul_inner_quadDir_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms I_mul_inner_quadDir_eq

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.norm_cgoPlaneWave_sub_quad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cgoPlaneWave_sub_quad_le

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.cgoQuadError_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoQuadError_eq

/--
info: 'MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D.tendsto_cgoQuadError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_cgoQuadError

end MathlibExtTest.Analysis.Scattering.CGOPlaneWaveQuadrature3D
