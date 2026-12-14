/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.EvenOddCompositionsClosed

/-!
# Axiom checks for `EvenOddCompositionsClosed`
-/

open MetaMathlibExt

/-- info: 'MetaMathlibExt.sum_distincts_neg_one_pow_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_distincts_neg_one_pow_card

/-- info: 'MetaMathlibExt.sum_distincts_mod_four_mul_neg_one_pow_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_distincts_mod_four_mul_neg_one_pow_card

/--
info: 'MetaMathlibExt.sum_distincts_mod_two_mul_add_one_neg_one_pow_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_distincts_mod_two_mul_add_one_neg_one_pow_card

/--
info: 'MetaMathlibExt.compositionOddMinusEven_parts_ge_modEq_two_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compositionOddMinusEven_parts_ge_modEq_two_mul_sub

/-- info: 'MetaMathlibExt.card_partition_franklin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_partition_franklin

/--
info: 'MetaMathlibExt.compositionOddMinusEven_huang_eq_sum_monomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compositionOddMinusEven_huang_eq_sum_monomial

/-- info: 'MetaMathlibExt.compositionOddMinusEven_parts_lt_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compositionOddMinusEven_parts_lt_eq_sum
