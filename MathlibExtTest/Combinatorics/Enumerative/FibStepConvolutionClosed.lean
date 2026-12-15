/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.FibStepConvolutionClosed

/-!
# Axiom checks for `FibStepConvolutionClosed`
-/

open MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted


/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fibStep_mul_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fibStep_mul_succ

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_sum_fibStep_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sum_fibStep_mul

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fibStep_mul_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fibStep_mul_add

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.fibStep_sub_one_eq_sum_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibStep_sub_one_eq_sum_sum

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fibStep_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fibStep_sub_eq

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.fibStepGF_triple_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibStepGF_triple_identity

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.fibStepGF_mixed_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fibStepGF_mixed_triple

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_fibStep_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_fibStep_triple

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fibStep_pred_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fibStep_pred_mul

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_neg_one_pow_sub_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_neg_one_pow_sub_even

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_neg_one_pow_sub_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_neg_one_pow_sub_odd

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fibStep_mul_sub_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fibStep_mul_sub_two

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_pell_fibStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_pell_fibStep

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_four_consecutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_four_consecutive

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_odd

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fibStep_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fibStep_window

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.mul_sum_fibStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_sum_fibStep

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_fib_mul_tetra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_fib_mul_tetra

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_sum_fib_mul_penta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_sum_fib_mul_penta

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_sum_penta_mul_trib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_sum_penta_mul_trib

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_sum_penta_mul_trib'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_sum_penta_mul_trib'

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_sum_jacobsthal_mul_trib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_sum_jacobsthal_mul_trib

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_pell_mul_fib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_pell_mul_fib

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_pell_fib_trib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_pell_fib_trib

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_compProdSum_pell_fib_trib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_compProdSum_pell_fib_trib

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_fib_trib_tetra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_fib_trib_tetra

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_compProdSum_trib_tetra_penta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_compProdSum_trib_tetra_penta

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_compProdSum_fib_tetra_penta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_compProdSum_fib_tetra_penta

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_compProdSum_fib_trib_penta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_compProdSum_fib_trib_penta

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.two_mul_compProdSum_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_compProdSum_four

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.sum_trib_mul_tetra_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_trib_mul_tetra_eq

/--
info: 'MathlibExt.Combinatorics.Enumerative.FibStepConvolutionWanted.compProdSum_fib_trib_tetra_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compProdSum_fib_trib_tetra_eq
