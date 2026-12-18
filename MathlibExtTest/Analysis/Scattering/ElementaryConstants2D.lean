/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryConstants2D

/-!
# 100% Elementary Closed-Form Constants for 2D Noisy Diffraction Tomography: axiom checks
-/

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.valueIntegral2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.valueIntegral2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.gradientIntegral2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.gradientIntegral2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.radialConst_le_pi_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.radialConst_le_pi_sq

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.volume_ballX_toReal_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.volume_ballX_toReal_rpow

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.measureUnivNNReal_volX_ballX_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.measureUnivNNReal_volX_ballX_rpow

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_oneLp_ballX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_oneLp_ballX

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_oneLp_disc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_oneLp_disc

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.gamma_one_fourth_le_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.gamma_one_fourth_le_eight

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.greenL2Mass_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.greenL2Mass_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_lsOp2D_oneLp_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_lsOp2D_oneLp_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.noisyThreshold2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.noisyThreshold2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitPairD2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitPairD2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitPairK2D_eq_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitPairK2D_eq_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitResolventBound2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitResolventBound2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_lsResolvent2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.norm_lsResolvent2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemNoiseLevel2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemNoiseLevel2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemNoiseLevel2D_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemNoiseLevel2D_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemNoiseLevel2D_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemNoiseLevel2D_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemStabilityConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemStabilityConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitStabilityConst2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.explicitStabilityConst2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.integral_norm_sq_sub_le_log_rate_elementary

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemArcNoiseLevel2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemArcNoiseLevel2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemArcNoiseLevel2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemArcNoiseLevel2D_le

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemArcStabilityConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.elemArcStabilityConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.arcStabilityConst2D_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.arcStabilityConst2D_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ElementaryConstants2D.integral_norm_sq_sub_le_log_of_arcs_elementary
