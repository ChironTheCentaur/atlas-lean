/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.real_inner_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_inner_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_sq_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habZeta_dot_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habZeta_dot_self

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_eq_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_eq_dot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_eq_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_eq_shift

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_sq_habSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_habSym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_map

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.two_mul_abs_inner_e1_le_norm_habSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_abs_inner_e1_le_norm_habSym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.abs_re_le_norm_habSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_re_le_norm_habSym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.half_norm_sq_le_norm_habSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_norm_sq_le_norm_habSym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habSym_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habSym_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habDeltaZeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habDeltaZeta

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.two_mul_neg_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.two_mul_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXdotHat_neg_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXdotHat_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXdotHat_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXdotHat_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXdot_neg_half_habDeltaZeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXdot_neg_half_habDeltaZeta

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.volume_habSym_freq_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_habSym_freq_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_norm_mul_norm_le_habXdotHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_norm_mul_norm_le_habXdotHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_inner_toL2_le_habXdot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_toL2_le_habXdot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_neg_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_neg_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_neg_half_le_habXdotHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_neg_half_le_habXdotHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_neg_half_le_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_neg_half_le_L2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.L2_le_habXHat_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms L2_le_habXHat_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_habSym_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_habSym_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXdotHigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXdotHigh_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.avg_habXdotHigh_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_habXdotHigh_le

/-! Usage checks. -/

example (τ : ℝ) (F : HabFrame) : ∑ j, habZeta τ F j ^ 2 = 0 := habZeta_dot_self τ F

example (τ : ℝ) (F : HabFrame) (u : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    habXdot τ F (-(1 / 2)) (habDeltaZeta τ F u) = habXdot τ F (1 / 2) u :=
  habXdot_neg_half_habDeltaZeta τ F u
