/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D

/-!
# Sup-norm Bukhgeim decay: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimSupDecay2D

open MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.integral_Ioi_inv_sq_add_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.integral_Ioi_inv_sq_add_sq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.integrableOn_Ioi_inv_sq_add_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.integrableOn_Ioi_inv_sq_add_sq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_bracket_inv_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_bracket_inv_dist

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_inv_dist_mul_bracket_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_inv_dist_mul_bracket_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_ball_rpow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_ball_rpow_neg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.one_lt_holdExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.one_lt_holdExp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.holdExp_lt_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.holdExp_lt_two

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.holderConjugate_holdExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.holderConjugate_holdExp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.holdConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.holdConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_kernel_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_kernel_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.norm_le_of_enorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.norm_le_of_enorm_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_kernel_mul_bracket_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.lintegral_kernel_mul_bracket_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.ae_norm_cauchyT_phase_le_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.ae_norm_cauchyT_phase_le_explicit

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.supConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.supConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.ae_norm_cauchyT_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.ae_norm_cauchyT_phase_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.ae_norm_conjCauchyT_phase_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D.ae_norm_conjCauchyT_phase_le

end MathlibExtTest.Analysis.Scattering.BukhgeimSupDecay2D
