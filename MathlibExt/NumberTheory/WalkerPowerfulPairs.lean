/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic
public import MathlibExt.NumberTheory.KFull
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Walker's theorem on consecutive powerful pairs

A natural number is powerful (`Nat.IsKFull 2`) when the square of each of its prime factors
divides it. Walker (1976) showed that there are infinitely many consecutive powerful numbers
`n` and `n + 1` such that neither of them is a perfect square. This answers the first question
of Erdős Problem 365 in the negative.

The proof uses the solutions of `8 * x ^ 2 - 23 ^ 3 * y ^ 2 = 1`. The pair `(39, 1)` is a
solution, because `8 * 39 ^ 2 = 12168 = 23 ^ 3 + 1`. The step
`(x, y) ↦ (24335 * x + 949026 * y, 24335 * y + 624 * x)` maps a solution to a larger solution,
because `24335 ^ 2 - 8 * 23 ^ 3 * 78 ^ 2 = 1`, `949026 = 78 * 23 ^ 3` and `624 = 78 * 8`. For
each solution, `n = 23 ^ 3 * y ^ 2` and `n + 1 = 2 ^ 3 * x ^ 2` are powerful, and they are not
squares because the exponent of `23` in `n` and the exponent of `2` in `n + 1` are odd.

## Main results

* `walkerPair`: a sequence of solutions of `2 ^ 3 * x ^ 2 = 23 ^ 3 * y ^ 2 + 1`.
* `isKFull_two_cube_mul_sq`: `p ^ 3 * m ^ 2` is powerful for a prime `p` and `m ≠ 0`.
* `not_isSquare_cube_mul_sq`: `p ^ 3 * m ^ 2` is not a square for a prime `p` and `m ≠ 0`.
* `infinite_consecutive_powerful_pairs_neither_square`: Walker's theorem.

## References

* David T. Walker, *Consecutive integer pairs of powerful numbers and related Diophantine
  equations*, Fibonacci Quart. 14 (1976), 111–116.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.NumberTheory.WalkerPowerfulPairs

/-- **Walker's solution sequence.** The solutions `(x, y)` of `2 ^ 3 * x ^ 2 = 23 ^ 3 * y ^ 2 + 1`
that start at `(39, 1)` and use the step
`(x, y) ↦ (24335 * x + 949026 * y, 24335 * y + 624 * x)`. -/
def walkerPair : ℕ → ℕ × ℕ
  | 0 => (39, 1)
  | k + 1 =>
    (24335 * (walkerPair k).1 + 949026 * (walkerPair k).2,
      24335 * (walkerPair k).2 + 624 * (walkerPair k).1)

@[simp] theorem walkerPair_zero : walkerPair 0 = (39, 1) := rfl

theorem walkerPair_succ (k : ℕ) :
    walkerPair (k + 1) =
      (24335 * (walkerPair k).1 + 949026 * (walkerPair k).2,
        24335 * (walkerPair k).2 + 624 * (walkerPair k).1) := rfl

/-- Each `walkerPair k = (x, y)` solves `2 ^ 3 * x ^ 2 = 23 ^ 3 * y ^ 2 + 1`. -/
theorem walkerPair_pell (k : ℕ) :
    2 ^ 3 * (walkerPair k).1 ^ 2 = 23 ^ 3 * (walkerPair k).2 ^ 2 + 1 := by
  induction k with
  | zero => norm_num [walkerPair_zero]
  | succ k ih =>
    rw [walkerPair_succ k]
    linarith [ih]

/-- Both coordinates of `walkerPair k` are positive. -/
theorem one_le_walkerPair (k : ℕ) : 1 ≤ (walkerPair k).1 ∧ 1 ≤ (walkerPair k).2 := by
  induction k with
  | zero => simp only [walkerPair_zero]; omega
  | succ k ih =>
    rw [walkerPair_succ k]
    omega

/-- The second coordinate of `walkerPair` strictly increases. -/
theorem walkerPair_snd_lt_succ (k : ℕ) : (walkerPair k).2 < (walkerPair (k + 1)).2 := by
  have h := one_le_walkerPair k
  rw [walkerPair_succ k]
  omega

/-- The smaller members `23 ^ 3 * y ^ 2` of the pairs strictly increase. -/
theorem strictMono_walkerPair : StrictMono fun k => 23 ^ 3 * (walkerPair k).2 ^ 2 := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h := walkerPair_snd_lt_succ k
  gcongr

/-- For a prime `p` and `m ≠ 0`, the number `p ^ 3 * m ^ 2` is powerful. -/
theorem isKFull_two_cube_mul_sq (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    Nat.IsKFull 2 (p ^ 3 * m ^ 2) := by
  refine ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hm), fun q hq hdvd => ?_⟩
  rcases hq.dvd_mul.mp hdvd with h | h
  · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    subst hqp
    exact (pow_dvd_pow q (by norm_num)).mul_right _
  · exact (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h) 2).mul_left _

/-- For a prime `p` and `m ≠ 0`, the number `p ^ 3 * m ^ 2` is not a square: the exponent of
`p` in it is odd. -/
theorem not_isSquare_cube_mul_sq (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    ¬ IsSquare (p ^ 3 * m ^ 2) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [hp.ne_zero, hm] at hr
  have h1 : (p ^ 3 * m ^ 2).factorization p = 3 + 2 * m.factorization p := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hm),
      Nat.factorization_pow, Nat.factorization_pow]
    simp [hp.factorization_self]
  have h2 : (r * r).factorization p = r.factorization p + r.factorization p := by
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
  rw [hr] at h1
  omega

/-- **Walker's theorem.** There are infinitely many `n` such that `n` and `n + 1` are both
powerful and neither of them is a perfect square. -/
theorem infinite_consecutive_powerful_pairs_neither_square :
    Set.Infinite {n : ℕ | Nat.IsKFull 2 n ∧ Nat.IsKFull 2 (n + 1) ∧
      ¬ IsSquare n ∧ ¬ IsSquare (n + 1)} := by
  refine Set.infinite_of_injective_forall_mem strictMono_walkerPair.injective fun k => ?_
  have hx : (walkerPair k).1 ≠ 0 := Nat.one_le_iff_ne_zero.mp (one_le_walkerPair k).1
  have hy : (walkerPair k).2 ≠ 0 := Nat.one_le_iff_ne_zero.mp (one_le_walkerPair k).2
  have h23 : Nat.Prime 23 := by norm_num
  have hsucc : 23 ^ 3 * (walkerPair k).2 ^ 2 + 1 = 2 ^ 3 * (walkerPair k).1 ^ 2 :=
    (walkerPair_pell k).symm
  simp only [Set.mem_ofPred_eq]
  refine ⟨isKFull_two_cube_mul_sq 23 _ h23 hy, ?_, not_isSquare_cube_mul_sq 23 _ h23 hy, ?_⟩
  · rw [hsucc]
    exact isKFull_two_cube_mul_sq 2 _ Nat.prime_two hx
  · rw [hsucc]
    exact not_isSquare_cube_mul_sq 2 _ Nat.prime_two hx

end MathlibExt.NumberTheory.WalkerPowerfulPairs
