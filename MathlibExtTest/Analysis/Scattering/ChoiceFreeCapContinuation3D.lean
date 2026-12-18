/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.ChoiceFreeCapContinuation3D

open MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.monoScale_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoScale_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.sum_monoScale_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_monoScale_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_coord_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coord_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_coord_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coord_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_mono_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mono_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_prod_sub_prod_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_prod_sub_prod_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_mono_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mono_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.polyFF_eq_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyFF_eq_left

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.polyFF_eq_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyFF_eq_right

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_sum_coeff_mono_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sum_coeff_mono_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_polyFF_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_polyFF_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_cos_le_exp_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_le_exp_one

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_sin_le_exp_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sin_le_exp_one

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_monoC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_monoC_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.monoC_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoC_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.monoC_add_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monoC_add_two_pi

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.differentiable_sum_monoC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_sum_monoC

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_poly_sub_clm_circle_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_poly_sub_clm_circle_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.polyStrip_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyStrip_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.contConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.sum_poly_strip_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_poly_strip_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_polyFF_sub_farField_le_of_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_polyFF_sub_farField_le_of_caps

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_coeffFun_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coeffFun_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.continuous_coeffFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_coeffFun

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.memLp_coeffFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_coeffFun

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_coeffL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coeffL2_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.coeFn_finset_sum_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_finset_sum_smul

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.sum_mono_mul_coeffFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_mono_mul_coeffFun

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.taylorTail_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorTail_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_planeWaveL2_sub_taylorL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWaveL2_sub_taylorL2_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.coeffBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeffBound_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.approxErr_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms approxErr_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_pair_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pair_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_pair_sub_pair_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_pair_sub_pair_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.exists_polyFF_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_polyFF_approx

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_gridC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gridC_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.exists_coeffNet_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_coeffNet_near

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_gridPt_round_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_gridPt_round_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.exists_capIdx_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_capIdx_near

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.capMisfit_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capMisfit_congr

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.capContinueChoiceFree_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capContinueChoiceFree_congr

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.continuous_uncurry_polyFF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_uncurry_polyFF

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.continuous_uncurry_capContinueChoiceFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_uncurry_capContinueChoiceFree

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.measurable_uncurry_capContinueChoiceFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_uncurry_capContinueChoiceFree

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.polyFF_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyFF_sub

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_polyFF_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_polyFF_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_add4_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_add4_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_capContinueChoiceFree_sub_le_of_params' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capContinueChoiceFree_sub_le_of_params

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.contConst_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contConst_mono

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.norm_capContinueChoiceFree_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capContinueChoiceFree_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.tendsto_holderStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_holderStep

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.tendsto_capContArcErr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_capContArcErr

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.tendsto_capContinueRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_capContinueRate

/--
info: 'MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D.capContinue_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capContinue_capstone

end MathlibExtTest.Analysis.Scattering.ChoiceFreeCapContinuation3D
