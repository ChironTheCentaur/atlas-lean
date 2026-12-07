/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.WalkerPowerfulPairs
import WantedExt.NumberTheory.WalkerPowerfulPairsWanted

namespace MathlibExtTest.NumberTheory.WalkerPowerfulPairs

open MathlibExt.NumberTheory.WalkerPowerfulPairs

-- The first pair is `23 ^ 3 = 12167` and `12168 = 2 ^ 3 * 39 ^ 2`.
example : walkerPair 0 = (39, 1) := rfl

example : 23 ^ 3 * (walkerPair 0).2 ^ 2 = 12167 ∧ 2 ^ 3 * (walkerPair 0).1 ^ 2 = 12168 := by
  simp

-- The second solution of `2 ^ 3 * x ^ 2 = 23 ^ 3 * y ^ 2 + 1`.
example : walkerPair 1 = (1898091, 48671) := by
  norm_num [walkerPair_succ]

example : 2 ^ 3 * 1898091 ^ 2 = 23 ^ 3 * 48671 ^ 2 + 1 := by
  norm_num

-- `12167 = 23 ^ 3` is powerful and not a square.
example : Nat.IsKFull 2 12167 ∧ ¬ IsSquare 12167 := by
  have h : (12167 : ℕ) = 23 ^ 3 * 1 ^ 2 := by norm_num
  rw [h]
  exact ⟨isKFull_two_cube_mul_sq 23 1 (by norm_num) one_ne_zero,
    not_isSquare_cube_mul_sq 23 1 (by norm_num) one_ne_zero⟩

/--
info: 'MathlibExt.NumberTheory.WalkerPowerfulPairs.infinite_consecutive_powerful_pairs_neither_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.NumberTheory.WalkerPowerfulPairs.infinite_consecutive_powerful_pairs_neither_square

/--
info: 'MathlibExt.NumberTheory.WalkerPowerfulPairsWanted.infinite_consecutive_powerful_pairs_neither_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.NumberTheory.WalkerPowerfulPairsWanted.infinite_consecutive_powerful_pairs_neither_square

end MathlibExtTest.NumberTheory.WalkerPowerfulPairs
