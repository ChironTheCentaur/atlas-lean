/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.ExponentialVersusFactorialWanted

/-! # Tests for Exponential versus Factorial Revisited (Gryszka, JIS 2025) -/

set_option autoImplicit false

open Real Filter Topology

namespace MathlibExtTest.Analysis.SpecialFunctions.Gamma.ExponentialVersusFactorial

-- Exact signature verification against the original WantedExt declarations.
example {a b : ℝ} (ha : Real.exp (1 / Real.exp 1) < a) (hab : a < b) :
    StrictMono (fun n : ℕ => (Real.logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1)) ∧
      ∃ L : ℝ, Tendsto (fun n : ℕ => (Real.logb a)^[n] ((fun x : ℝ => b ^ x)^[n] 1))
        atTop (𝓝 L) :=
  MetaMathlibExt.iterate_logb_tetration_strictMono_and_converges ha hab

example {a b : ℝ} (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b)
    (hab : a ≠ b) :
    ∃ N : ℕ, ∃ k : ℤ, ∃ c : ℕ → ℝ, (∃ L : ℝ, Tendsto c atTop (𝓝 L)) ∧
      ∀ n ≥ N, 0 ≤ (n : ℤ) + k ∧ 1 < c n ∧ c n < b ∧
        (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[((n : ℤ) + k).toNat] (c n) :=
  MetaMathlibExt.exists_tetration_eq_iterate_rpow_eventually ha hb hab

example {a b : ℝ} (ha : Real.exp (1 / Real.exp 1) < a) (hb : Real.exp (1 / Real.exp 1) < b)
    {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ, ∃ c ∈ Set.Ioc 1 b, (fun x : ℝ => a ^ x)^[n] 1 = (fun x : ℝ => b ^ x)^[p] c :=
  MetaMathlibExt.exists_tetration_eq_iterate_rpow ha hb hn

example {k : ℕ} (hk : 3 ≤ k) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ 10 ∧
        ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Set.Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun x : ℝ => 10 ^ x)^[((n : ℤ) + ℓ).toNat] L /
          (((Nat.factorial^[n] k : ℕ) : ℝ) * Real.log ((Nat.factorial^[n] k : ℕ) : ℝ)))
        atTop (𝓝 (1 / Real.log 10)) :=
  MetaMathlibExt.exists_iterate_factorial_eq_iterate_rpow_ten hk

example {k : ℕ} (hk : 3 ≤ k) :
    ∃ b : ℕ → ℝ, (∀ n ≥ 1, Real.exp (1 / Real.exp 1) < b n ∧
        ((Nat.factorial^[n] k : ℕ) : ℝ) = (fun x : ℝ => b n ^ x)^[n] 1) ∧
      ∃ L ≤ ((k.factorial : ℕ) : ℝ), Tendsto b atTop (𝓝 L) :=
  MetaMathlibExt.exists_iterate_factorial_eq_tetration hk

example {z b x : ℝ} (hz : 1 < z) (hΓz : Real.Gamma z = z) (hb : Real.exp (1 / Real.exp 1) < b)
    (hx : z < x) :
    ∃ ℓ : ℤ, ∃ N : ℕ, 0 < N ∧ ∃ c : ℕ → ℝ, ∃ L : ℝ,
      (∀ n ≥ N, 0 ≤ (n : ℤ) + ℓ ∧ 1 < c n ∧ c n ≤ b ∧
        Real.Gamma^[n] x = (fun y : ℝ => b ^ y)^[((n : ℤ) + ℓ).toNat] (c n)) ∧
      StrictMonoOn c (Set.Ici N) ∧ Tendsto c atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => (fun y : ℝ => b ^ y)^[((n : ℤ) + ℓ).toNat] L /
          ((Real.Gamma^[n] x - 1) * Real.log (Real.Gamma^[n] x - 1)))
        atTop (𝓝 (1 / Real.log b)) :=
  MetaMathlibExt.exists_iterate_Gamma_eq_iterate_rpow hz hΓz hb hx

example {z b : ℝ} (hz : 1 < z) (hΓz : Real.Gamma z = z) (hb : z < b) :
    ∃ x : ℕ → ℝ, (∀ n ≥ 1, (fun y : ℝ => b ^ y)^[n] 1 = Real.Gamma^[n] (x n)) ∧
      (∃ L : ℝ, Tendsto x atTop (𝓝 L)) ∧ ∃ M : ℕ, StrictAntiOn x (Set.Ici M) :=
  MetaMathlibExt.exists_tetration_eq_iterate_Gamma hz hΓz hb

/--
info: 'MetaMathlibExt.iterate_logb_tetration_strictMono_and_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.iterate_logb_tetration_strictMono_and_converges

/--
info: 'MetaMathlibExt.exists_tetration_eq_iterate_rpow_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.exists_tetration_eq_iterate_rpow_eventually

/--
info: 'MetaMathlibExt.exists_tetration_eq_iterate_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.exists_tetration_eq_iterate_rpow

/--
info: 'MetaMathlibExt.exists_iterate_factorial_eq_iterate_rpow_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.exists_iterate_factorial_eq_iterate_rpow_ten

/--
info: 'MetaMathlibExt.exists_iterate_factorial_eq_tetration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.exists_iterate_factorial_eq_tetration

/--
info: 'MetaMathlibExt.exists_iterate_Gamma_eq_iterate_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.exists_iterate_Gamma_eq_iterate_rpow

/--
info: 'MetaMathlibExt.exists_tetration_eq_iterate_Gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.exists_tetration_eq_iterate_Gamma

end MathlibExtTest.Analysis.SpecialFunctions.Gamma.ExponentialVersusFactorial
