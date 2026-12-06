/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategy
import Mathlib.Tactic.NormNum

/-!
# Tests for Press–Dyson zero-determinant strategies
-/

@[expose] public section

open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

namespace DomainsTest.Biology.Ecology.ZeroDeterminantStrategy

-- In the standard Prisoner's Dilemma (T = 5, R = 3, P = 1, S = 0), X can fix Y's score at 2.
example : ∃ p : Fin 4 → ℝ, IsStrategy p ∧
    ∀ q : Fin 4 → ℝ, IsStrategy q → ∀ v : Fin 4 → ℝ,
      IsStationary (markovMatrix p q) v → v ⬝ᵥ payoffY 3 0 5 1 = 2 := by
  obtain ⟨p, hp, _, _, _, _, _, hfix⟩ :=
    exists_strategy_fixing_score (R := 3) (S := 0) (T := 5) (P := 1)
      (by norm_num) (by norm_num) (by norm_num) 2 ⟨by norm_num, by norm_num⟩
  exact ⟨p, hp, hfix⟩

/--
info: 'WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.zeroDeterminant_linear_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.zeroDeterminant_linear_relation

/--
info: 'WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.exists_strategy_fixing_score' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.exists_strategy_fixing_score

/--
info: 'WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.own_score_singular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted.own_score_singular

end DomainsTest.Biology.Ecology.ZeroDeterminantStrategy
