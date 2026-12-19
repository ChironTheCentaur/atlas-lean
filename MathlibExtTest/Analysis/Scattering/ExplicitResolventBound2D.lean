/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.ExplicitResolventBound2D

/-!
# 2D explicit resolvent bound: API checks

Every declaration of `ExplicitResolventBound2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.massBar2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.massBar2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.energyConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.energyConst2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.hahnerConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.hahnerConst2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.mainCoef2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.mainCoef2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailCoef2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailCoef2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailZ2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailZ2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutK2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutK2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutL2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutL2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutP2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutP2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.mainE₀2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.mainE₀2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.totalC₀2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.totalC₀2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.explicitResolventBound2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.explicitResolventBound2D

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.massBar2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.massBar2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.hahnerConst2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.hahnerConst2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.farFieldLip2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.farFieldLip2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.energyConst2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.energyConst2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.helmholtzBound2D_nonneg'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.helmholtzBound2D_nonneg'

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.valueIntegral2D_nonneg'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.valueIntegral2D_nonneg'

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.mainCoef2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.mainCoef2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailCoef2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailCoef2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailZ2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tailZ2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutK2D_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutK2D_ge

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutL2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutL2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutP2D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.cutP2D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tail_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.tail_le_half

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.totalC₀2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.totalC₀2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_le_one

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.explicitResolventBound2D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.explicitResolventBound2D_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.pow_four_le_of_or' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.pow_four_le_of_or

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.le_of_main_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.le_of_main_ineq

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.le_of_sq_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.le_of_sq_le_two

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_oneLp_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_oneLp_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.integral_norm_lsSource2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.integral_norm_lsSource2D_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_lsFarField2D_pow_four_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_lsFarField2D_pow_four_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_data_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_data_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_le_of_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_le_of_norm_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_le_norm_sub_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.lowerConst2D_le_norm_sub_of_passive

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_inverse_le_of_lowerBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_inverse_le_of_lowerBound

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_lsResolvent2D_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.norm_lsResolvent2D_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.integral_norm_sq_sub_le_log_rate_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.ExplicitResolventBound2D.integral_norm_sq_sub_le_log_rate_explicit
