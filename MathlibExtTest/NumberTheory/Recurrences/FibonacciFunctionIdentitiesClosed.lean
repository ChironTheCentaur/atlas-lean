/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.FibonacciFunctionIdentitiesClosed

open MetaMathlibExt

/--
info: 'MetaMathlibExt.lucas_fib_weighted_binomial_sum_even_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lucas_fib_weighted_binomial_sum_even_step

/--
info: 'MetaMathlibExt.sum_lucas_div_fib_sq_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_lucas_div_fib_sq_add_one

/--
info: 'MetaMathlibExt.fib_cube_mul_sum_choose_lucas_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fib_cube_mul_sum_choose_lucas_pow

/--
info: 'MetaMathlibExt.ten_mul_fib_cube_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ten_mul_fib_cube_dvd

/--
info: 'MetaMathlibExt.gibonacci_candido_derivative_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_candido_derivative_identity

/--
info: 'MetaMathlibExt.gibonacci_sum_sq_mul_sum_lucas_like' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_sum_sq_mul_sum_lucas_like

/--
info: 'MetaMathlibExt.generalized_fibonacci_gelin_cesaro_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_fibonacci_gelin_cesaro_derivative

/--
info: 'MetaMathlibExt.alternating_sum_fib_sq_fib_div_fib_pow_four_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternating_sum_fib_sq_fib_div_fib_pow_four_sub

/--
info: 'MetaMathlibExt.sum_two_pow_lucasV_div_lucasU_sq_doubling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_two_pow_lucasV_div_lucasU_sq_doubling

/--
info: 'MetaMathlibExt.five_gibonacci_mul_sub_two_gibonacci' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms five_gibonacci_mul_sub_two_gibonacci

/--
info: 'MetaMathlibExt.gibonacci_triple_product_seed_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_triple_product_seed_identity

/--
info: 'MetaMathlibExt.gibonacci_add_gibonacci_eq_lucas_combination' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_add_gibonacci_eq_lucas_combination

/--
info: 'MetaMathlibExt.gibonacci_seed_lucas_like_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_seed_lucas_like_identity

/--
info: 'MetaMathlibExt.alternating_binomial_sum_fib_cube_mul_gibonacci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternating_binomial_sum_fib_cube_mul_gibonacci

/--
info: 'MetaMathlibExt.alternating_binomial_sum_four_gibonacci_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternating_binomial_sum_four_gibonacci_product

/--
info: 'MetaMathlibExt.six_mul_sum_gibonacci_sq_mul_sum_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms six_mul_sum_gibonacci_sq_mul_sum_mixed

/--
info: 'MetaMathlibExt.four_gibonacci_melham_type_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms four_gibonacci_melham_type_identity

/--
info: 'MetaMathlibExt.gibonacci_product_four_index_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_product_four_index_identity

/--
info: 'MetaMathlibExt.gibonacci_candido_two_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_candido_two_sequence

/--
info: 'MetaMathlibExt.gibonacci_candido_four_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_candido_four_sequence

/--
info: 'MetaMathlibExt.gibonacci_gelin_cesaro_two_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_gelin_cesaro_two_sequence

/--
info: 'MetaMathlibExt.lucas_mul_gibonacci_seed_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lucas_mul_gibonacci_seed_sub_eq

/--
info: 'MetaMathlibExt.gibonacci_catalan_type_two_sequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_catalan_type_two_sequence

/--
info: 'MetaMathlibExt.gibonacci_div_fib_sq_add_one_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gibonacci_div_fib_sq_add_one_identity

/--
info: 'MetaMathlibExt.horadam_sub_root_mul_div_eq_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms horadam_sub_root_mul_div_eq_zpow

/--
info: 'MetaMathlibExt.horadam_product_exchange_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms horadam_product_exchange_identity

/--
info: 'MetaMathlibExt.horadam_companion_lucas_mul_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms horadam_companion_lucas_mul_identity

/--
info: 'MetaMathlibExt.generalizedFibonacci_binet_add_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms generalizedFibonacci_binet_add_eq_add

/--
info: 'MetaMathlibExt.generalizedFibonacci_function_deriv_re' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms generalizedFibonacci_function_deriv_re
