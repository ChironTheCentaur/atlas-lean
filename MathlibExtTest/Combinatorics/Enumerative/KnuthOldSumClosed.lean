/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthOldSumClosed

open MetaMathlibExt

/--
info: 'MetaMathlibExt.gammaBinom_natCast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gammaBinom_natCast

/--
info: 'MetaMathlibExt.gammaBinom_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gammaBinom_zero_right

/--
info: 'MetaMathlibExt.integral_cos_half_cpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_cos_half_cpow

/--
info: 'MetaMathlibExt.integral_sin_half_cpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_sin_half_cpow

/--
info: 'MetaMathlibExt.integral_cos_pow_mul_sin_cpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_cos_pow_mul_sin_cpow

/--
info: 'MetaMathlibExt.knuth_old_sum_gammaBinom_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms knuth_old_sum_gammaBinom_shift

/--
info: 'MetaMathlibExt.knuth_old_sum_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms knuth_old_sum_gammaBinom

/--
info: 'MetaMathlibExt.sum_choose_two_mul_inv_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_two_mul_inv_gammaBinom

/--
info: 'MetaMathlibExt.sum_choose_two_mul_sub_one_inv_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_two_mul_sub_one_inv_gammaBinom

/--
info: 'MetaMathlibExt.sum_choose_odd_div_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_odd_div_two_mul_add_one

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_two_pow_div_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_choose_two_pow_div_add_one

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_gammaBinom_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_choose_gammaBinom_complement

/--
info: 'MetaMathlibExt.sum_choose_gammaBinom_convolution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_gammaBinom_convolution

/--
info: 'MetaMathlibExt.sum_inv_gammaBinom_of_binomial_poly_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_inv_gammaBinom_of_binomial_poly_identity

/--
info: 'MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_shift_of_binomial_poly_identity

/--
info: 'MetaMathlibExt.sum_gammaBinom_shift_of_binomial_poly_identity'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_shift_of_binomial_poly_identity'

/--
info: 'MetaMathlibExt.sum_neg_one_pow_inv_gammaBinom_of_binomial_poly_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_inv_gammaBinom_of_binomial_poly_identity

/--
info: 'MetaMathlibExt.sum_two_param_gammaBinom_of_binomial_poly_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_two_param_gammaBinom_of_binomial_poly_identity

/--
info: 'MetaMathlibExt.sum_gammaBinom_of_binomial_poly_identity_q_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_of_binomial_poly_identity_q_even

/--
info: 'MetaMathlibExt.sum_gammaBinom_of_binomial_poly_identity_q_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_of_binomial_poly_identity_q_odd

/--
info: 'MetaMathlibExt.sum_gammaBinom_of_binomial_poly_identity_p_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_of_binomial_poly_identity_p_even

/--
info: 'MetaMathlibExt.sum_gammaBinom_of_binomial_poly_identity_p_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_of_binomial_poly_identity_p_odd

/--
info: 'MetaMathlibExt.sum_gammaBinom_of_poly_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_gammaBinom_of_poly_identity

/--
info: 'MetaMathlibExt.sum_neg_one_pow_gammaBinom_of_poly_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_gammaBinom_of_poly_identity

/--
info: 'MetaMathlibExt.sum_inv_gammaBinom_one_sub_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_inv_gammaBinom_one_sub_pow

/--
info: 'MetaMathlibExt.knuth_poly_gammaBinom_one_sub_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms knuth_poly_gammaBinom_one_sub_pow

/--
info: 'MetaMathlibExt.sum_choose_centralBinom_succ_one_sub_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_centralBinom_succ_one_sub_pow

/--
info: 'MetaMathlibExt.two_param_poly_gammaBinom_one_sub_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_param_poly_gammaBinom_one_sub_pow

/--
info: 'MetaMathlibExt.sum_catalan_succ_choose_one_sub_pow_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_catalan_succ_choose_one_sub_pow_symm

/--
info: 'MetaMathlibExt.knuth_poly_gammaBinom_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms knuth_poly_gammaBinom_mul_pow

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_inv_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_choose_inv_gammaBinom

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_two_pow_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_choose_two_pow_gammaBinom

/--
info: 'MetaMathlibExt.sum_choose_two_pow_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_two_pow_gammaBinom

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_two_pow_catalan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_choose_two_pow_catalan

/--
info: 'MetaMathlibExt.sum_neg_one_pow_sub_choose_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_sub_choose_gammaBinom

/--
info: 'MetaMathlibExt.sum_neg_one_pow_sub_choose_four_pow_div_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_neg_one_pow_sub_choose_four_pow_div_succ

/--
info: 'MetaMathlibExt.sum_choose_two_mul_gammaBinom_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_two_mul_gammaBinom_even

/--
info: 'MetaMathlibExt.sum_choose_two_mul_sub_one_gammaBinom_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_choose_two_mul_sub_one_gammaBinom_odd

/--
info: 'MetaMathlibExt.waring_sum_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms waring_sum_gammaBinom

/--
info: 'MetaMathlibExt.simons_sum_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simons_sum_gammaBinom

/--
info: 'MetaMathlibExt.simons_two_param_gammaBinom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simons_two_param_gammaBinom
