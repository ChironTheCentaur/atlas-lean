/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryWiring2D

/-!
# Elementary 2D constants wired into reconstruction, optimality and Sobolev scaling: axioms
-/

@[expose] public section

set_option autoImplicit false

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.elemNoiseLevel2D_two_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.elemNoiseLevel2D_two_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.explicitStabilityConst2D_two_mul_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.explicitStabilityConst2D_two_mul_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.elemArcNoiseLevel2D_two_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.elemArcNoiseLevel2D_two_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.arcStabilityConst2D_two_mul_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.arcStabilityConst2D_two_mul_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.elemArcNoiseLevel2D_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.elemArcNoiseLevel2D_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.tendsto_elemReconRate2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.tendsto_elemReconRate2D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.tendsto_elemArcReconRate2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.tendsto_elemArcReconRate2D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.isLipc_recon2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.isLipc_recon2D

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.isLipc_recon2DArcs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.isLipc_recon2DArcs

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_recon2D_sub_le_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_recon2DArcs_sub_le_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.norm_contrastLp_recon2D_sub_sq_le_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.norm_contrastLp_recon2DArcs_sub_sq_le_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.logType_sharp2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.logType_sharp2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.logType_sharp2D_arcs_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.logType_sharp2D_arcs_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_sub_le_full2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_sub_le_full2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.sqrt_integral_norm_sq_sub_le_full2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.sqrt_integral_norm_sq_sub_le_full2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_weighted_fourier_sub_le_full2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_sub_le_arcs2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_norm_sq_sub_le_arcs2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.sqrt_integral_norm_sq_sub_le_arcs2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.sqrt_integral_norm_sq_sub_le_arcs2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.integral_weighted_fourier_sub_le_arcs2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.sobolevLogStabilityBound_full2D_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryWiring2D.sobolevLogStabilityBound_arcs2D_elementary
