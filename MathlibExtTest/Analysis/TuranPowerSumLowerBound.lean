/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.TuranPowerSumLowerBound
import Mathlib.Tactic.NormNum

/-! # Tests for Turán's power sum problem (Erdős Problem 519) -/

namespace MathlibExtTest.Analysis.TuranPowerSumLowerBound

open MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted

-- The proved statement is the wanted one, word for word.
example : powerSumMaxBoundedBelow ↔ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), z 0 = 1 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ c < ‖∑ i, z i ^ k‖ := Iff.rfl

-- Two copies of `1`: the first power sum is already `2 > 1 / 6`.
example : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ (1 / 6 : ℝ) < ‖∑ i : Fin 2, (fun _ => (1 : ℂ)) i ^ k‖ :=
  exists_one_sixth_lt_norm_powerSum 1 (fun _ => 1) rfl

-- `1` and `-1`: the odd power sums vanish, so the witness is forced to be `k = 2`.
example : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
    (1 / 6 : ℝ) < ‖∑ i : Fin 2, (![1, -1] : Fin 2 → ℂ) i ^ k‖ :=
  exists_one_sixth_lt_norm_powerSum 1 ![1, -1] rfl

-- The averaging step gives nonvanishing for the constant recurrence `Z m = 1`, `s = 0`.
example : (fun _ : ℕ => (1 : ℂ)) 5 ≠ 0 :=
  ne_zero_of_rec 5 (by norm_num) (fun _ => 1) (fun _ => 0) rfl (fun _ _ _ => by norm_num)
    (fun m _ _ => by simp)

/--
info:
'MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted.powerSumMaxBoundedBelow_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms powerSumMaxBoundedBelow_holds

end MathlibExtTest.Analysis.TuranPowerSumLowerBound
