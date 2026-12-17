/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND`
-/

open MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.hankel_expSum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankel_expSum_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.rank_hankel_expSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_hankel_expSum_le

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.nodeMatrix_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nodeMatrix_self

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.det_hankel_expSum_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_hankel_expSum_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.rank_hankel_expSum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_hankel_expSum_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.pronyPoly_monic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pronyPoly_monic

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.natDegree_pronyPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms natDegree_pronyPoly

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.eval_pronyPoly_node' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_pronyPoly_node

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.sum_coeff_pronyPoly_mul_expSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_coeff_pronyPoly_mul_expSum

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSum_add_K_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSum_add_K_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSum_eq_zero_of_forall_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSum_eq_zero_of_forall_lt

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSum_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSum_append

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSum_eq_of_forall_lt_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSum_eq_of_forall_lt_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSum_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSum_shift

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSum_eq_of_consecutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSum_eq_of_consecutive

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.hankel_completion_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankel_completion_unique

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.hankel_completion_unique_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankel_completion_unique_matrix

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.exists_expSum_agree_two_mul_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_expSum_agree_two_mul_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.hankelND_expSumND_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankelND_expSumND_eq

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.rank_hankelND_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_hankelND_le

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSumND_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSumND_line

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.prod_pow_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_pow_update

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSumND_eq_zero_of_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSumND_eq_zero_of_box

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSumND_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSumND_append

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.expSumND_eq_of_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expSumND_eq_of_box

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.hankel_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hankel_add

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.sum_normSq_hankel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_normSq_hankel_le

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.norm_filter_residual_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_filter_residual_le

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.softThreshold_prox_strong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms softThreshold_prox_strong

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.softThreshold_prox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms softThreshold_prox

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.softThreshold_prox_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms softThreshold_prox_unique

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.svt_prox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms svt_prox

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.svt_prox_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms svt_prox_unique

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.abs_softThreshold_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_softThreshold_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.softThreshold_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms softThreshold_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.softThreshold_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms softThreshold_ne_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.card_svt_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_svt_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.LowRankHankelMatrixCompletionTomographyND.low_rank_hankel_completion_tomography_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms low_rank_hankel_completion_tomography_ND
