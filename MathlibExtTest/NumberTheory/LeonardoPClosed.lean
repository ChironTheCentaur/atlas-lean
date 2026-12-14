/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPClosed

open MathlibExt.NumberTheory.LeonardoPWanted

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.sum_leonardoPK_stride' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_leonardoPK_stride

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.fibonacciP_eq_seqAZ_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibonacciP_eq_seqAZ_sub

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.seqAZ_eq_sum_fibonacciP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms seqAZ_eq_sum_fibonacciP

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.seqAZ_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms seqAZ_recurrence

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.seqBZ_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms seqBZ_recurrence

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.seqAZ_eq_seqBZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms seqAZ_eq_seqBZ

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.rMatrix_mul_companionQ_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rMatrix_mul_companionQ_pow

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.h_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms h_add_eq

/--
info: 'MathlibExt.NumberTheory.LeonardoPWanted.leonardoPK_honsberger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leonardoPK_honsberger
