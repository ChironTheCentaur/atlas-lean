/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation

open MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.contDiff_dirDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_dirDeriv

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.dirDeriv_dirDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_dirDeriv_apply

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.dirDeriv_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_comm

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.laplacian_eq_lap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_lap

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.dirDeriv_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDeriv_sum

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.lap_dirDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_dirDeriv

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.lap_dirDeriv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_dirDeriv_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.contDiff_iterDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_iterDir

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.iterDir_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterDir_succ

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.lap_iterDir_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lap_iterDir_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.deriv_smoothTransition_eq_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_smoothTransition_eq_zero_of_lt

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.deriv_smoothTransition_eq_zero_of_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_smoothTransition_eq_zero_of_gt

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.exists_bound_deriv_smoothTransition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_deriv_smoothTransition

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.contDiff_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_cutoff

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.cutoff_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_nonneg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.cutoff_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_le_one

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.cutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_eq_one

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.cutoff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.tsupport_cutoff_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsupport_cutoff_subset

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.hasCompactSupport_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_cutoff

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.fderiv_cutoff_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_cutoff_apply

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.stBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stBound_nonneg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.abs_deriv_smoothTransition_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_deriv_smoothTransition_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.sum_inner_basis_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_inner_basis_sq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.sum_fderiv_cutoff_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fderiv_cutoff_sq_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.fderiv_apply_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_sq_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.fderiv_cutoff_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_cutoff_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.integrable_of_continuous_of_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_continuous_of_vanish

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.continuous_dirDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_dirDeriv

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.caccioppoli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caccioppoli

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.setIntegral_sq_mono_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_sq_mono_ball

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.iterDir_sq_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterDir_sq_integral_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.hasDerivAt_iterDir_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_iterDir_line

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.continuous_iterDir_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_iterDir_line

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.eq_integral_of_iterDir_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_integral_of_iterDir_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.sq_intervalIntegral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_intervalIntegral_mul_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.integral_taylor_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_taylor_weight

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.setIntegral_translate_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_translate_closedBall

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.sq_integral_translate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_integral_translate_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.iterDir_eq_zero_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterDir_eq_zero_of_eqOn

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.pow_div_factorial_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pow_div_factorial_mul_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.propRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms propRadius_pos

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.eq_zero_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_translate

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.eq_zero_of_harmonic_of_eq_zero_on_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_harmonic_of_eq_zero_on_open

/--
info: 'MathlibExt.Analysis.InnerProductSpace.HarmonicUniqueContinuation.eqOn_of_harmonic_of_eqOn_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eqOn_of_harmonic_of_eqOn_open
