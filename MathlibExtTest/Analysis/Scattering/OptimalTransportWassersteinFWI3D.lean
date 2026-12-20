/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D`
-/

open MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_le_matchCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_le_matchCost

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.exists_matchCost_eq_w2sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_matchCost_eq_w2sq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.matchCost_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matchCost_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_self

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.matchCost_one_le_of_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matchCost_one_le_of_monotone

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_eq_sorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_eq_sorted

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_comp_perm_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_comp_perm_left

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_comp_perm_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_comp_perm_right

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.sortedAtoms_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sortedAtoms_monotone

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_eq_quantile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_eq_quantile

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.matchCost_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matchCost_shift

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_shift

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_shift_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_shift_self

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_shift_misfit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_shift_misfit

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.strictConvexOn_w2sq_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictConvexOn_w2sq_shift

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_shift_misfit_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_shift_misfit_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.hasDerivAt_w2sq_shift_misfit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_w2sq_shift_misfit

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2_critical_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2_critical_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.gdIter_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gdIter_sub

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.gdIter_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gdIter_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2sq_eq_sortedCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2sq_eq_sortedCost

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.hasDerivAt_sortedCost_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sortedCost_update

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.cdf_map_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdf_map_add

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.cdfQuantile_map_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cdfQuantile_map_add

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2QuantileSq_map_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2QuantileSq_map_add

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2QuantileSq_map_add_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2QuantileSq_map_add_self

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.measurable_quantilePair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_quantilePair

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.quantileCoupling_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quantileCoupling_fst

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.quantileCoupling_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quantileCoupling_snd

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.integral_quantileCoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_quantileCoupling

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2_integrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2_integrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2ShiftMisfit_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2ShiftMisfit_eq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2ShiftMisfit_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2ShiftMisfit_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2ShiftMisfit_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2ShiftMisfit_period

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2ShiftMisfit_half_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2ShiftMisfit_half_period

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.not_convexOn_l2ShiftMisfit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_convexOn_l2ShiftMisfit

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.hasDerivAt_l2ShiftMisfit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_l2ShiftMisfit

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2_gradient_neg_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2_gradient_neg_of_mem

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2_vs_l2_at_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2_vs_l2_at_period

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2Misfit3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2Misfit3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.convexOn_w2Misfit3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexOn_w2Misfit3D

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2Misfit3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2Misfit3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.w2Misfit3D_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms w2Misfit3D_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalTransportWassersteinFWI3D.l2_spurious_model_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l2_spurious_model_3D
