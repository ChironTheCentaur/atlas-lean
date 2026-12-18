/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

/-!
# Tests for `MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.MandacheMetricEntropyOptimality

open MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hasDiamPartition_mono_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDiamPartition_mono_card

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hasDiamPartition_mono_diam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDiamPartition_mono_diam

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hasDiamPartition_mono_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDiamPartition_mono_set

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hasDiamPartition_of_ball_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDiamPartition_of_ball_cover

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hasDiamPartition_of_dist_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDiamPartition_of_dist_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.leCam_two_point_dist_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leCam_two_point_dist_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_ne_dist_le_of_partition_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ne_dist_le_of_partition_lt

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.minimax_lower_bound_of_partition_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimax_lower_bound_of_partition_lt

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hammingDist_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hammingDist_self

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hammingDist_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hammingDist_comm

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hammingDist_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hammingDist_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.hammingBall_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hammingBall_card

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.binomial_partial_sum_le_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms binomial_partial_sum_le_pow

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.two_pow_quarter_mul_ball_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_pow_quarter_mul_ball_le

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_varshamov_gilbert_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_varshamov_gilbert_code

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_orthogonal_packet_packing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_orthogonal_packet_packing

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_real_interval_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_real_interval_partition

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_complex_ball_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_complex_ball_partition

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_weighted_coeff_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_weighted_coeff_partition

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.expDecayCoverConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expDecayCoverConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_exp_decay_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_exp_decay_partition

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.entropyNoiseThreshold_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entropyNoiseThreshold_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.entropyLogConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entropyLogConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.mandache_entropy_log_minimax_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mandache_entropy_log_minimax_lower_bound

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.exists_delta_holder_lt_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_delta_holder_lt_log

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.mandache_entropy_rules_out_conditional_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mandache_entropy_rules_out_conditional_holder

/--
info: 'MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality.mandache_entropy_rules_out_every_holder_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mandache_entropy_rules_out_every_holder_rate

end MathlibExtTest.Analysis.Scattering.MandacheMetricEntropyOptimality
