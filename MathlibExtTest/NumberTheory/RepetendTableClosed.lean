/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepetendTableClosed

/-!
# Axiom checks for `RepetendTableClosed`
-/

open MetaMathlibExt

/--
info: 'MetaMathlibExt.repetend_digit_pow_mul_eq_of_mul_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_digit_pow_mul_eq_of_mul_modEq_one

/--
info: 'MetaMathlibExt.repetend_last_column_inv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_last_column_inv_eq

/--
info: 'MetaMathlibExt.card_orderOf_eq_two_eq_two_pow_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_orderOf_eq_two_eq_two_pow_sub_one

/--
info: 'MetaMathlibExt.repetend_block_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_block_sum_eq

/--
info: 'MetaMathlibExt.pow_add_half_mod_eq_and_digit_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_add_half_mod_eq_and_digit_add

/--
info: 'MetaMathlibExt.pow_modEq_pow_of_modEq_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_modEq_pow_of_modEq_six

/--
info: 'MetaMathlibExt.pow_mod_relations_of_orderOf_eq_six_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_mod_relations_of_orderOf_eq_six_mul

/--
info: 'MetaMathlibExt.repetend_digit_sub_mem_zero_n' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_digit_sub_mem_zero_n

/--
info: 'MetaMathlibExt.pow_mod_eq_sub_one_of_orderOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_mod_eq_sub_one_of_orderOf_eq

/--
info: 'MetaMathlibExt.pow_mod_eq_pow_mod_add_one_of_crt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_mod_eq_pow_mod_add_one_of_crt

/--
info: 'MetaMathlibExt.repetend_columns_eq_of_crt_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_eq_of_crt_sq

/--
info: 'MetaMathlibExt.repetend_columns_ne_of_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_ne_of_le_two

/--
info: 'MetaMathlibExt.repetend_columns_ne_of_card_eq_one_or_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_ne_of_card_eq_one_or_three

/--
info: 'MetaMathlibExt.repetend_columns_ne_of_card_two_of_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_ne_of_card_two_of_three

/--
info: 'MetaMathlibExt.repetend_columns_ne_of_card_two_of_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_ne_of_card_two_of_four

/--
info: 'MetaMathlibExt.pow_mod_eqs_of_orderOf_eq_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pow_mod_eqs_of_orderOf_eq_six

/--
info: 'MetaMathlibExt.repetend_digit_diffs_of_orderOf_eq_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_digit_diffs_of_orderOf_eq_six

/--
info: 'MetaMathlibExt.repetend_column_zero_ne_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_column_zero_ne_five

/--
info: 'MetaMathlibExt.repetend_columns_one_to_three_ne_zero_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_one_to_three_ne_zero_five

/--
info: 'MetaMathlibExt.repetend_column_four_ne_zero_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_column_four_ne_zero_five

/--
info: 'MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_one_to_four_pairwise_ne

/--
info: 'MetaMathlibExt.repetend_columns_ne_of_three_pow_of_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_ne_of_three_pow_of_six

/--
info: 'MetaMathlibExt.eq_of_card_small_bases_orderOf_six_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_card_small_bases_orderOf_six_eq_two

/--
info: 'MetaMathlibExt.repetend_columns_ne_of_card_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_ne_of_card_le_three

/--
info: 'MetaMathlibExt.long_division_remainders_erase_one_eq_small_bases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms long_division_remainders_erase_one_eq_small_bases

/--
info: 'MetaMathlibExt.card_orderOf_eq_totient_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_orderOf_eq_totient_classification

/--
info: 'MetaMathlibExt.sign_balance_shifted_linear_residues' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sign_balance_shifted_linear_residues

/--
info: 'MetaMathlibExt.card_coprime_not_sq_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms card_coprime_not_sq_modEq_one

/--
info: 'MetaMathlibExt.repetend_columns_match_iff_triple_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms repetend_columns_match_iff_triple_sum_eq
