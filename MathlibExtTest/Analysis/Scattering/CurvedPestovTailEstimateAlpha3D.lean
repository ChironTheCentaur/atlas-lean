/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovTailEstimateAlpha3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovStability3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.setIntegral_eq_of_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_eq_of_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.integral_mul_sphProj_mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_sphProj_mixed

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.setIntegral_mul_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_mul_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.fibreProj_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibreProj_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.contDiff_vgrad_fibreProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_vgrad_fibreProj

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.contDiff_divV_vgrad_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_divV_vgrad_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.divV_vgrad_eq_zero_of_slice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divV_vgrad_eq_zero_of_slice

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.normSq_covX_vgrad_ge_mode_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normSq_covX_vgrad_ge_mode_two

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.vgrad_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vgrad_sub

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.tailPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailPart

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.setIntegral_mul_fibreProj_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_mul_fibreProj_self

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.vEnergy_tail_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vEnergy_tail_split

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.IsFibreQuad.mode_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsFibreQuad.mode_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.vgrad_congr_of_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vgrad_congr_of_eventuallyEq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.setIntegral_vgrad_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_vgrad_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.alpha_mul_normSq_covX_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_mul_normSq_covX_le

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.wNormSq_quad_add_mode_one_le_alpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wNormSq_quad_add_mode_one_le_alpha

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovStability3D.wNormSq_quad_add_mode_one_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wNormSq_quad_add_mode_one_le_half
