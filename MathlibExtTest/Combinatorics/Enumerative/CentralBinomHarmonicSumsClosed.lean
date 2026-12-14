/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSumsClosed

open MetaMathlibExt

/--
info: 'MetaMathlibExt.centralBinomPowSum_oddHarmonic_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms centralBinomPowSum_oddHarmonic_recursion

/--
info: 'MetaMathlibExt.centralBinomPowSum_harmonic_two_mul_recursion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms centralBinomPowSum_harmonic_two_mul_recursion

/--
info: 'MetaMathlibExt.sum_choose_harmonic_diff_rStirling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_choose_harmonic_diff_rStirling

/--
info: 'MetaMathlibExt.sum_choose_harmonic_diff_pow_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_choose_harmonic_diff_pow_le_three

/--
info: 'MetaMathlibExt.centralBinomPowSum_oddHarmonic_eq_rStirling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms centralBinomPowSum_oddHarmonic_eq_rStirling

/--
info: 'MetaMathlibExt.sum_centralBinom_one_sub_oddHarmonic_eq_rStirling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_centralBinom_one_sub_oddHarmonic_eq_rStirling

/--
info: 'MetaMathlibExt.sum_four_pow_centralBinom_oddHarmonic_eq_stirling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_four_pow_centralBinom_oddHarmonic_eq_stirling

/--
info: 'MetaMathlibExt.sum_four_pow_centralBinom_one_sub_oddHarmonic_eq_stirling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_four_pow_centralBinom_one_sub_oddHarmonic_eq_stirling

/--
info: 'MetaMathlibExt.sum_alternating_inv_centralBinom_oddHarmonic_eq_stirling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_alternating_inv_centralBinom_oddHarmonic_eq_stirling

/--
info: 'MetaMathlibExt.sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling
