/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionsOddPartsClosed

open MetaMathlibExt

/--
info: 'MetaMathlibExt.overpartitionOdd_pentagonal_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_pentagonal_recurrence

/--
info: 'MetaMathlibExt.overpartitionOdd_triangular_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_triangular_recurrence

/--
info: 'MetaMathlibExt.overpartitionOdd_eq_sum_partition_pentagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_eq_sum_partition_pentagonal

/--
info: 'MetaMathlibExt.distinctEvenParts_triangular_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms distinctEvenParts_triangular_recurrence

/--
info: 'MetaMathlibExt.distinctEvenParts_square_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms distinctEvenParts_square_recurrence

/--
info: 'MetaMathlibExt.overpartitionOdd_eq_sum_distinctOddParts_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_eq_sum_distinctOddParts_triangular

/--
info: 'MetaMathlibExt.overpartitionOdd_eq_sum_overpartition_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_eq_sum_overpartition_square

/--
info: 'MetaMathlibExt.overpartitionOdd_odd_eq_two_mul_sum_overpartition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_odd_eq_two_mul_sum_overpartition

/--
info: 'MetaMathlibExt.overpartitionOdd_even_eq_sum_overpartition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_even_eq_sum_overpartition

/--
info: 'MetaMathlibExt.overpartitionOdd_eq_sum_partsNotTwoModFour_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_eq_sum_partsNotTwoModFour_triangular

/--
info: 'MetaMathlibExt.partsNotTwoModFour_triangular_sum_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms partsNotTwoModFour_triangular_sum_even

/--
info: 'MetaMathlibExt.distinctPartsBipartition_eq_sum_partition_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distinctPartsBipartition_eq_sum_partition_triangular

/--
info: 'MetaMathlibExt.overpartitionOdd_pentagonal_sum_eq_oddDistincts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_pentagonal_sum_eq_oddDistincts

/--
info: 'MetaMathlibExt.overpartitionOdd_triangular_sum_eq_distincts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms overpartitionOdd_triangular_sum_eq_distincts

/--
info: 'MetaMathlibExt.distincts_pentagonal_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms distincts_pentagonal_recurrence
