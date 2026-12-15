/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Analysis.SpecialFunctions.Pow.NegRpowBranch
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.GelinCesaroAlternatingSum
public import MathlibExt.NumberTheory.Recurrences.GibonacciCatalanIdentity
public import MathlibExt.NumberTheory.Recurrences.GibonacciDOcagneIdentity
public import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciFactorIdentity
public import MathlibExt.NumberTheory.Recurrences.GibonacciFibonacciLucasIdentity
public import MathlibExt.NumberTheory.Recurrences.GibonacciIndexDoubling
public import MathlibExt.NumberTheory.Recurrences.GibonacciLucasLikeSum
public import MathlibExt.NumberTheory.Recurrences.GibonacciLucasMultiplier
public import MathlibExt.NumberTheory.Recurrences.GibonacciProductSum
public import MathlibExt.NumberTheory.Recurrences.GibonacciShiftedProduct
public import MathlibExt.NumberTheory.Recurrences.GibonacciTripleProduct
public import MathlibExt.NumberTheory.Recurrences.LucasFibonacciTelescoping
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fibonacci identities via Fibonacci functions

Proves all 29 statements from Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*,
Journal of Integer Sequences 27 (2024), Article 24.6.2, stated in
`WantedExt.NumberTheory.Recurrences.FibonacciFunctionIdentitiesWanted`.

Most identities are proved through the Binet form: a gibonacci sequence is
`A φ ^ n + B ψ ^ n` for every integer `n`, so after splitting the exponents an identity becomes
a polynomial identity in the golden ratio, which reduces modulo `φ ^ 2 = φ + 1`.
-/

namespace MetaMathlibExt

open Real Finset
open scoped goldenRatio

namespace fibonacciFunctionIdentitiesClosed

theorem gib_unique (f : ℤ → ℝ) (hf : ∀ j : ℤ, f (j + 2) = f (j + 1) + f j)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ n, f n = 0 := by
  have up : ∀ n : ℕ, f n = 0 ∧ f (n + 1) = 0 := by
    intro n; induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := hf n; push_cast at *; rw [show (n:ℤ) + 1 + 1 = n + 2 by ring, this, ih.1, ih.2]; simp
  have down : ∀ n : ℕ, f (-n) = 0 ∧ f (-n + 1) = 0 := by
    intro n; induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨?_, by simpa [show -((n:ℤ) + 1) + 1 = -n by ring] using ih.1⟩
      have := hf (-(n:ℤ) - 1)
      rw [show -(n:ℤ) - 1 + 2 = -n + 1 by ring, show -(n:ℤ) - 1 + 1 = -n by ring, ih.1,
          ih.2] at this
      push_cast; rw [show -((n:ℤ) + 1) = -n - 1 by ring]; linarith
  intro n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (up m).1
  · exact (down m).1

theorem horadam_unique {P Q : ℝ} (hQ : Q ≠ 0) (f : ℤ → ℝ)
    (hf : ∀ j : ℤ, f (j + 2) = P * f (j + 1) - Q * f j)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ n, f n = 0 := by
  have up : ∀ n : ℕ, f n = 0 ∧ f (n + 1) = 0 := by
    intro n; induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have := hf n; push_cast at *; rw [show (n:ℤ) + 1 + 1 = n + 2 by ring, this, ih.1, ih.2]; simp
  have down : ∀ n : ℕ, f (-n) = 0 ∧ f (-n + 1) = 0 := by
    intro n; induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨?_, by simpa [show -((n:ℤ) + 1) + 1 = -n by ring] using ih.1⟩
      have := hf (-(n:ℤ) - 1)
      rw [show -(n:ℤ) - 1 + 2 = -n + 1 by ring, show -(n:ℤ) - 1 + 1 = -n by ring, ih.1, ih.2]
        at this
      push_cast; rw [show -((n:ℤ) + 1) = -n - 1 by ring]
      have : Q * f (-(n:ℤ) - 1) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hQ
  intro n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (up m).1
  · exact (down m).1

/-- Two solutions of a Horadam recurrence that agree at `0` and `1` agree everywhere. -/
theorem horadam_ext {P Q : ℝ} (hQ : Q ≠ 0) (f g : ℤ → ℝ)
    (hf : ∀ j : ℤ, f (j + 2) = P * f (j + 1) - Q * f j)
    (hg : ∀ j : ℤ, g (j + 2) = P * g (j + 1) - Q * g j)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (n : ℤ) : f n = g n := by
  have := horadam_unique hQ (fun n => f n - g n) (fun j => by simp only [hf, hg]; ring)
    (by simp [h0]) (by simp [h1]) n
  linarith

theorem gib_binet (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) :
    ∃ A B : ℝ, ∀ n : ℤ, G n = A * φ ^ n + B * ψ ^ n := by
  refine ⟨(G 1 - ψ * G 0) / √5, (φ * G 0 - G 1) / √5, fun n => ?_⟩
  have h5 : √5 ≠ 0 := by positivity
  have := gib_unique (fun n => G n - ((G 1 - ψ * G 0) / √5 * φ ^ n + (φ * G 0 - G 1) / √5 * ψ ^ n))
    (by
      intro j
      simp only [zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero, hG]
      have h1 : φ ^ (2:ℤ) = φ ^ (1:ℤ) + 1 := by simp [goldenRatio_sq]
      have h2 : ψ ^ (2:ℤ) = ψ ^ (1:ℤ) + 1 := by simp [goldenConj_sq]
      rw [h1, h2]; ring)
    (by simp; field_simp; ring)
    (by simp; field_simp; rw [← goldenRatio_sub_goldenConj]; ring) n
  linarith

theorem fib_gold (n : ℤ) : (Int.fib n : ℝ) = (φ ^ n - ψ ^ n) * (2 * φ - 1) / 5 := by
  rw [coe_intFib_eq]
  have : √5 = 2 * φ - 1 := by rw [goldenRatio]; ring
  rw [← this]; field_simp; rw [Real.sq_sqrt (by norm_num)]

theorem neg_one_zpow (n : ℤ) : (-1 : ℝ) ^ n = φ ^ n * ψ ^ n := by
  rw [← mul_zpow, goldenRatio_mul_goldenConj]


theorem psi_zpow (n : ℤ) : ψ ^ n = (-1 : ℝ) ^ n * (φ ^ n)⁻¹ := by
  rw [neg_one_zpow, mul_comm (φ ^ n), mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero _ goldenRatio_ne_zero),
    mul_one]

theorem neg_one_zpow_sq (n : ℤ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp

theorem ep2 {e : ℝ} (he : e ^ 2 = 1) : e ^ 2 = 1 := he
theorem ep3 {e : ℝ} (he : e ^ 2 = 1) : e ^ 3 = e := by rw [pow_succ, he, one_mul]
theorem ep4 {e : ℝ} (he : e ^ 2 = 1) : e ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, he]; simp
theorem ep5 {e : ℝ} (he : e ^ 2 = 1) : e ^ 5 = e := by rw [pow_succ, ep4 he, one_mul]
theorem ep6 {e : ℝ} (he : e ^ 2 = 1) : e ^ 6 = 1 := by rw [pow_succ, ep5 he, ← sq, he]
theorem ep7 {e : ℝ} (he : e ^ 2 = 1) : e ^ 7 = e := by rw [pow_succ, ep6 he, one_mul]
theorem ep8 {e : ℝ} (he : e ^ 2 = 1) : e ^ 8 = 1 := by rw [pow_succ, ep7 he, ← sq, he]
theorem ep9 {e : ℝ} (he : e ^ 2 = 1) : e ^ 9 = e := by rw [pow_succ, ep8 he, one_mul]
theorem ep10 {e : ℝ} (he : e ^ 2 = 1) : e ^ 10 = 1 := by rw [pow_succ, ep9 he, ← sq, he]
theorem ep11 {e : ℝ} (he : e ^ 2 = 1) : e ^ 11 = e := by rw [pow_succ, ep10 he, one_mul]
theorem ep12 {e : ℝ} (he : e ^ 2 = 1) : e ^ 12 = 1 := by rw [pow_succ, ep11 he, ← sq, he]
theorem ep13 {e : ℝ} (he : e ^ 2 = 1) : e ^ 13 = e := by rw [pow_succ, ep12 he, one_mul]
theorem ep14 {e : ℝ} (he : e ^ 2 = 1) : e ^ 14 = 1 := by rw [pow_succ, ep13 he, ← sq, he]
theorem ep15 {e : ℝ} (he : e ^ 2 = 1) : e ^ 15 = e := by rw [pow_succ, ep14 he, one_mul]
theorem ep16 {e : ℝ} (he : e ^ 2 = 1) : e ^ 16 = 1 := by rw [pow_succ, ep15 he, ← sq, he]
theorem ep17 {e : ℝ} (he : e ^ 2 = 1) : e ^ 17 = e := by rw [pow_succ, ep16 he, one_mul]
theorem ep18 {e : ℝ} (he : e ^ 2 = 1) : e ^ 18 = 1 := by rw [pow_succ, ep17 he, ← sq, he]
theorem ep19 {e : ℝ} (he : e ^ 2 = 1) : e ^ 19 = e := by rw [pow_succ, ep18 he, one_mul]
theorem ep20 {e : ℝ} (he : e ^ 2 = 1) : e ^ 20 = 1 := by rw [pow_succ, ep19 he, ← sq, he]
theorem ep21 {e : ℝ} (he : e ^ 2 = 1) : e ^ 21 = e := by rw [pow_succ, ep20 he, one_mul]
theorem ep22 {e : ℝ} (he : e ^ 2 = 1) : e ^ 22 = 1 := by rw [pow_succ, ep21 he, ← sq, he]
theorem ep23 {e : ℝ} (he : e ^ 2 = 1) : e ^ 23 = e := by rw [pow_succ, ep22 he, one_mul]
theorem ep24 {e : ℝ} (he : e ^ 2 = 1) : e ^ 24 = 1 := by rw [pow_succ, ep23 he, ← sq, he]

theorem fibN_gold (n : ℕ) : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) * (2 * φ - 1) / 5 := by
  have := fib_gold n
  rw [Int.fib_natCast, zpow_natCast, zpow_natCast] at this
  exact_mod_cast this

theorem psi_pow (n : ℕ) : ψ ^ n = (-1 : ℝ) ^ n * (φ ^ n)⁻¹ := by
  rw [← goldenRatio_mul_goldenConj, mul_pow, mul_comm (φ ^ n), mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ goldenRatio_ne_zero), mul_one]

theorem neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

theorem gp2 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 2 = 1 * x + 1 := by rw [hx]; ring
theorem gp3 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 3 = 2 * x + 1 := by
  rw [pow_succ, gp2 hx]; linear_combination 1 * hx
theorem gp4 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 4 = 3 * x + 2 := by
  rw [pow_succ, gp3 hx]; linear_combination 2 * hx
theorem gp5 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 5 = 5 * x + 3 := by
  rw [pow_succ, gp4 hx]; linear_combination 3 * hx
theorem gp6 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 6 = 8 * x + 5 := by
  rw [pow_succ, gp5 hx]; linear_combination 5 * hx
theorem gp7 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 7 = 13 * x + 8 := by
  rw [pow_succ, gp6 hx]; linear_combination 8 * hx
theorem gp8 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 8 = 21 * x + 13 := by
  rw [pow_succ, gp7 hx]; linear_combination 13 * hx
theorem gp9 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 9 = 34 * x + 21 := by
  rw [pow_succ, gp8 hx]; linear_combination 21 * hx
theorem gp10 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 10 = 55 * x + 34 := by
  rw [pow_succ, gp9 hx]; linear_combination 34 * hx
theorem gp11 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 11 = 89 * x + 55 := by
  rw [pow_succ, gp10 hx]; linear_combination 55 * hx
theorem gp12 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 12 = 144 * x + 89 := by
  rw [pow_succ, gp11 hx]; linear_combination 89 * hx
theorem gp13 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 13 = 233 * x + 144 := by
  rw [pow_succ, gp12 hx]; linear_combination 144 * hx
theorem gp14 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 14 = 377 * x + 233 := by
  rw [pow_succ, gp13 hx]; linear_combination 233 * hx
theorem gp15 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 15 = 610 * x + 377 := by
  rw [pow_succ, gp14 hx]; linear_combination 377 * hx
theorem gp16 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 16 = 987 * x + 610 := by
  rw [pow_succ, gp15 hx]; linear_combination 610 * hx
theorem gp17 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 17 = 1597 * x + 987 := by
  rw [pow_succ, gp16 hx]; linear_combination 987 * hx
theorem gp18 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 18 = 2584 * x + 1597 := by
  rw [pow_succ, gp17 hx]; linear_combination 1597 * hx
theorem gp19 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 19 = 4181 * x + 2584 := by
  rw [pow_succ, gp18 hx]; linear_combination 2584 * hx
theorem gp20 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 20 = 6765 * x + 4181 := by
  rw [pow_succ, gp19 hx]; linear_combination 4181 * hx
theorem gp21 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 21 = 10946 * x + 6765 := by
  rw [pow_succ, gp20 hx]; linear_combination 6765 * hx
theorem gp22 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 22 = 17711 * x + 10946 := by
  rw [pow_succ, gp21 hx]; linear_combination 10946 * hx
theorem gp23 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 23 = 28657 * x + 17711 := by
  rw [pow_succ, gp22 hx]; linear_combination 17711 * hx
theorem gp24 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 24 = 46368 * x + 28657 := by
  rw [pow_succ, gp23 hx]; linear_combination 28657 * hx
theorem gp25 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 25 = 75025 * x + 46368 := by
  rw [pow_succ, gp24 hx]; linear_combination 46368 * hx
theorem gp26 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 26 = 121393 * x + 75025 := by
  rw [pow_succ, gp25 hx]; linear_combination 75025 * hx
theorem gp27 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 27 = 196418 * x + 121393 := by
  rw [pow_succ, gp26 hx]; linear_combination 121393 * hx
theorem gp28 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 28 = 317811 * x + 196418 := by
  rw [pow_succ, gp27 hx]; linear_combination 196418 * hx
theorem gp29 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 29 = 514229 * x + 317811 := by
  rw [pow_succ, gp28 hx]; linear_combination 317811 * hx
theorem gp30 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 30 = 832040 * x + 514229 := by
  rw [pow_succ, gp29 hx]; linear_combination 514229 * hx
theorem gp31 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 31 = 1346269 * x + 832040 := by
  rw [pow_succ, gp30 hx]; linear_combination 832040 * hx
theorem gp32 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 32 = 2178309 * x + 1346269 := by
  rw [pow_succ, gp31 hx]; linear_combination 1346269 * hx
theorem gp33 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 33 = 3524578 * x + 2178309 := by
  rw [pow_succ, gp32 hx]; linear_combination 2178309 * hx
theorem gp34 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 34 = 5702887 * x + 3524578 := by
  rw [pow_succ, gp33 hx]; linear_combination 3524578 * hx
theorem gp35 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 35 = 9227465 * x + 5702887 := by
  rw [pow_succ, gp34 hx]; linear_combination 5702887 * hx
theorem gp36 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 36 = 14930352 * x + 9227465 := by
  rw [pow_succ, gp35 hx]; linear_combination 9227465 * hx
theorem gp37 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 37 = 24157817 * x + 14930352 := by
  rw [pow_succ, gp36 hx]; linear_combination 14930352 * hx
theorem gp38 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 38 = 39088169 * x + 24157817 := by
  rw [pow_succ, gp37 hx]; linear_combination 24157817 * hx
theorem gp39 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 39 = 63245986 * x + 39088169 := by
  rw [pow_succ, gp38 hx]; linear_combination 39088169 * hx
theorem gp40 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 40 = 102334155 * x + 63245986 := by
  rw [pow_succ, gp39 hx]; linear_combination 63245986 * hx
theorem gp41 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 41 = 165580141 * x + 102334155 := by
  rw [pow_succ, gp40 hx]; linear_combination 102334155 * hx
theorem gp42 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 42 = 267914296 * x + 165580141 := by
  rw [pow_succ, gp41 hx]; linear_combination 165580141 * hx
theorem gp43 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 43 = 433494437 * x + 267914296 := by
  rw [pow_succ, gp42 hx]; linear_combination 267914296 * hx
theorem gp44 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 44 = 701408733 * x + 433494437 := by
  rw [pow_succ, gp43 hx]; linear_combination 433494437 * hx
theorem gp45 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 45 = 1134903170 * x + 701408733 := by
  rw [pow_succ, gp44 hx]; linear_combination 701408733 * hx
theorem gp46 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 46 = 1836311903 * x + 1134903170 := by
  rw [pow_succ, gp45 hx]; linear_combination 1134903170 * hx
theorem gp47 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 47 = 2971215073 * x + 1836311903 := by
  rw [pow_succ, gp46 hx]; linear_combination 1836311903 * hx
theorem gp48 {x : ℝ} (hx : x ^ 2 = x + 1) : x ^ 48 = 4807526976 * x + 2971215073 := by
  rw [pow_succ, gp47 hx]; linear_combination 2971215073 * hx

theorem psi_eq : ψ = 1 - φ := by rw [one_sub_goldenConj]
theorem phi_inv : φ⁻¹ = φ - 1 := by rw [inv_goldenRatio, psi_eq]; ring
theorem psi_inv : ψ⁻¹ = -φ := inv_goldenConj


theorem lucas_gold (n : ℕ) : (lucasNumber n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasNumber]; norm_num
  | one => simp [lucasNumber, goldenRatio_add_goldenConj]
  | more n ih1 ih2 =>
    rw [show lucasNumber (n + 2) = lucasNumber (n + 1) + lucasNumber n from rfl]
    push_cast
    rw [ih1, ih2]
    have hx := goldenRatio_sq
    have hy := goldenConj_sq
    generalize φ = x at *
    generalize ψ = y at *
    linear_combination (-x ^ n) * hx - y ^ n * hy

theorem lucas_int (n : ℕ) :
    (lucasNumber n : ℝ) = (Int.fib ((n : ℤ) - 1) : ℝ) + (Int.fib ((n : ℤ) + 1) : ℝ) := by
  rw [lucas_gold, fib_gold, fib_gold, zpow_sub₀ goldenRatio_ne_zero, zpow_sub₀ goldenConj_ne_zero,
    zpow_add₀ goldenRatio_ne_zero, zpow_add₀ goldenConj_ne_zero, zpow_natCast, zpow_natCast,
    zpow_one, zpow_one]
  have h0 := goldenRatio_ne_zero
  have h1 := goldenConj_ne_zero
  rw [psi_eq] at *
  have hx := goldenRatio_sq
  generalize φ ^ n = a
  generalize (1 - φ) ^ n = b
  generalize φ = x at *
  field_simp
  ring_nf
  simp only [gp2 hx, gp3 hx, gp4 hx]
  ring_nf

/-- Closed form of a sum of products of two gibonacci sequences. -/
theorem sum_range_gib_mul (X Y : ℤ → ℝ) (hX : ∀ j : ℤ, X (j + 2) = X (j + 1) + X j)
    (hY : ∀ j : ℤ, Y (j + 2) = Y (j + 1) + Y j) (x y : ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, X (x + j) * Y (y + j) =
      (X (m + x - 1) * Y (m + y) + X (m + x) * Y (m + y - 1) - X x * Y (y - 1) -
        X (x - 1) * Y y) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have e1 := hX (m + x - 1)
    have e2 := hY (m + y - 1)
    rw [show (m : ℤ) + x - 1 + 2 = m + x + 1 by ring, show (m : ℤ) + x - 1 + 1 = m + x by ring]
      at e1
    rw [show (m : ℤ) + y - 1 + 2 = m + y + 1 by ring, show (m : ℤ) + y - 1 + 1 = m + y by ring]
      at e2
    push_cast
    rw [show (m : ℤ) + 1 + x - 1 = m + x by ring, show (m : ℤ) + 1 + y - 1 = m + y by ring,
      show (m : ℤ) + 1 + x = m + x + 1 by ring, show (m : ℤ) + 1 + y = m + y + 1 by ring, e1, e2,
      add_comm x, add_comm y]
    ring

theorem gib_succ (X : ℤ → ℝ) (hX : ∀ j : ℤ, X (j + 2) = X (j + 1) + X j) (m : ℤ) :
    X (m + 1) = X m + X (m - 1) := by
  have := hX (m - 1); rwa [show m - 1 + 2 = m + 1 by ring, show m - 1 + 1 = m by ring] at this

theorem gib_pred (X : ℤ → ℝ) (hX : ∀ j : ℤ, X (j + 2) = X (j + 1) + X j) (m : ℤ) :
    X (m - 2) = X m - X (m - 1) := by
  have := hX (m - 2); rw [show m - 2 + 2 = m by ring, show m - 2 + 1 = m - 1 by ring] at this
  linarith

theorem gib_shifts (X : ℤ → ℝ) (hX : ∀ j : ℤ, X (j + 2) = X (j + 1) + X j) (m : ℤ) :
    X (m + 2) = X (m + 1) + X m ∧ X (m + 3) = 2 * X (m + 1) + X m ∧
      X (m + 4) = 3 * X (m + 1) + 2 * X m ∧ X (m + 5) = 5 * X (m + 1) + 3 * X m := by
  have h2 := hX m
  have h3 := hX (m + 1)
  have h4 := hX (m + 2)
  have h5 := hX (m + 3)
  simp only [add_assoc] at h3 h4 h5
  norm_num at h3 h4 h5
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [h3, h2]; ring
  · rw [h4, h3, h2]; ring
  · rw [h5, h4, h3, h2]; ring

theorem delta5 (E G H I : ℤ → ℝ) (hE : ∀ j : ℤ, E (j + 2) = E (j + 1) + E j)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j) (k r s t y : ℤ) :
    (fwdDiff 1)^[5] (fun j : ℤ => E (j + k) * G (j + r) * H (j + s) * I (j + t)) y =
      25 * (E (y + 3 + k) * G (y + 3 + r) * H (y + 3 + s) * I (y + 3 + t) -
        E (y + 2 + k) * G (y + 2 + r) * H (y + 2 + s) * I (y + 2 + t)) := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [Nat.reduceAdd, Int.reduceNeg, Int.nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, sum_range_succ, range_one,
    sum_singleton, tsub_zero, Nat.choose, Nat.cast_one, CharP.cast_eq_zero, add_zero,
    Nat.add_one_sub_one, Nat.cast_ofNat, Nat.reduceSub, even_two, Even.neg_pow, one_pow, one_mul,
    pow_one, neg_mul, tsub_self, pow_zero]
  simp only [show ∀ c x : ℤ, y + c + x = (y + x) + c from fun c x => by ring]
  obtain ⟨e2, e3, e4, e5⟩ := gib_shifts E hE (y + k)
  obtain ⟨g2, g3, g4, g5⟩ := gib_shifts G hG (y + r)
  obtain ⟨h2, h3, h4, h5⟩ := gib_shifts H hH (y + s)
  obtain ⟨i2, i3, i4, i5⟩ := gib_shifts I hI (y + t)
  rw [e2, e3, e4, e5, g2, g3, g4, g5, h2, h3, h4, h5, i2, i3, i4, i5]
  ring

theorem alt_binom_four
    (E G H I : ℤ → ℝ) (hE : ∀ j : ℤ, E (j + 2) = E (j + 1) + E j)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j) (n : ℕ) (k r s t : ℤ) :
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
        E (j + k) * G (j + r) * H (j + s) * I (j + t) =
      (25 : ℝ) ^ n *
        (E (2 * n + k + 1) * G (2 * n + r + 1) * H (2 * n + s + 1) * I (2 * n + t + 1) -
          E (2 * n + k) * G (2 * n + r) * H (2 * n + s) * I (2 * n + t)) := by
  set P : ℤ → ℝ := fun j => E (j + k) * G (j + r) * H (j + s) * I (j + t) with hP
  set Q := fwdDiff 1 P with hQ
  have hQ4 : ∀ y, (fwdDiff 1)^[4] Q y = 25 * Q (y + 2) := by
    intro y
    rw [hQ, ← Function.iterate_succ_apply, delta5 E G H I hE hG hH hI]
    simp only [hP, fwdDiff]
    ring_nf
  have hQn : ∀ (m : ℕ) (y : ℤ), (fwdDiff 1)^[4 * m] Q y = 25 ^ m * Q (y + 2 * m) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      have h4 : (fwdDiff 1)^[4] Q = (25 : ℝ) • (fun z => Q (z + 2)) := by
        ext z; simp [hQ4]
      rw [show 4 * (m + 1) = 4 * m + 4 by ring, Function.iterate_add_apply, h4,
        fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_comp_add, ih]
      push_cast
      rw [smul_eq_mul, pow_succ]
      ring_nf
  have hmain : (fwdDiff 1)^[4 * n + 1] P 0 = 25 ^ n * Q (2 * n) := by
    rw [Function.iterate_succ_apply, ← hQ, hQn]; simp
  rw [fwdDiff_iter_eq_sum_shift] at hmain
  have hsign : ∀ j ∈ Finset.range (4 * n + 1 + 1),
      ((-1 : ℤ) ^ (4 * n + 1 - j) * ((4 * n + 1).choose j : ℤ)) • P (0 + j • (1 : ℤ)) =
        -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
          E (j + k) * G (j + r) * H (j + s) * I (j + t) := by
    intro j hj
    have hjle : j ≤ 4 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (-1 : ℝ) ^ (4 * n + 1 - j) = -(-1 : ℝ) ^ j := by
      have h1 : (-1 : ℝ) ^ (4 * n + 1 - j) * (-1) ^ j = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hjle, pow_succ, pow_mul]; norm_num
      have h2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linear_combination (-1 : ℝ) ^ j * h1 - (-1 : ℝ) ^ (4 * n + 1 - j) * h2
    rw [zsmul_eq_mul]
    push_cast
    rw [hpow]
    simp only [hP, zero_add]
    ring_nf
  rw [Finset.sum_congr rfl hsign] at hmain
  rw [hmain]
  simp only [hQ, hP, fwdDiff]
  rw [show (2 * n : ℤ) + 1 + k = 2 * n + k + 1 by ring,
      show (2 * n : ℤ) + 1 + r = 2 * n + r + 1 by ring,
    show (2 * n : ℤ) + 1 + s = 2 * n + s + 1 by ring,
        show (2 * n : ℤ) + 1 + t = 2 * n + t + 1 by ring]

/-- Replace `φ ^ k` and `ψ ^ k` by fresh nonzero variables. -/
scoped macro "gold_atom " k:term : tactic =>
  `(tactic| (have := zpow_ne_zero $k goldenRatio_ne_zero
             have := zpow_ne_zero $k goldenConj_ne_zero
             generalize φ ^ $k = a at *
             generalize ψ ^ $k = b at *))

/-- Replace `φ ^ k` by a fresh nonzero variable and `ψ ^ k` by `(-1) ^ k / φ ^ k`, keeping the
relation `((-1) ^ k) ^ 2 = 1`. -/
scoped macro "gold_atom_sign " k:term:max e:ident he:ident : tactic =>
  `(tactic| (have := zpow_ne_zero $k goldenRatio_ne_zero
             have $he := neg_one_zpow_sq $k
             have := zpow_ne_zero $k (by norm_num : (-1 : ℝ) ≠ 0)
             rw [psi_zpow $k] at *
             generalize φ ^ $k = a at *
             generalize (-1 : ℝ) ^ $k = $e at *))

/-- Natural-number version of `gold_atom_sign`. -/
scoped macro "gold_atom_sign_nat " k:term:max e:ident he:ident : tactic =>
  `(tactic| (have := pow_ne_zero $k goldenRatio_ne_zero
             have $he := neg_one_pow_sq $k
             have := pow_ne_zero $k (by norm_num : (-1 : ℝ) ≠ 0)
             rw [psi_pow $k] at *
             generalize φ ^ $k = a at *
             generalize (-1 : ℝ) ^ $k = $e at *))

/-- Split integer powers of `φ` and `ψ`, after the sequences are in Binet form. -/
scoped macro "gold_split" : tactic =>
  `(tactic| simp only [fib_gold, neg_one_zpow, zpow_add₀ goldenRatio_ne_zero,
    zpow_add₀ goldenConj_ne_zero, zpow_sub₀ goldenRatio_ne_zero, zpow_sub₀ goldenConj_ne_zero,
    zpow_neg, zpow_one, zpow_zero, zpow_ofNat])

/-- Close a polynomial identity in `φ`, `ψ` and the generalized atoms. -/
scoped macro "gold_finish" : tactic =>
  `(tactic| (rw [psi_eq] at *
             have hx := goldenRatio_sq
             have h0 := goldenRatio_ne_zero
             have h1' : 1 - φ ≠ 0 := by rw [← psi_eq]; exact goldenConj_ne_zero
             generalize φ = x at *
             field_simp
             ring_nf
             set_option linter.unusedSimpArgs false in
             simp only [gp2 hx, gp3 hx, gp4 hx, gp5 hx, gp6 hx, gp7 hx, gp8 hx, gp9 hx, gp10 hx,
               gp11 hx, gp12 hx, gp13 hx, gp14 hx, gp15 hx, gp16 hx, gp17 hx, gp18 hx, gp19 hx,
               gp20 hx, gp21 hx, gp22 hx, gp23 hx, gp24 hx, gp25 hx, gp26 hx, gp27 hx, gp28 hx,
               gp29 hx, gp30 hx, gp31 hx, gp32 hx, gp33 hx, gp34 hx, gp35 hx, gp36 hx, gp37 hx,
               gp38 hx, gp39 hx, gp40 hx, gp41 hx, gp42 hx, gp43 hx, gp44 hx, gp45 hx, gp46 hx,
               gp47 hx, gp48 hx]
             ring_nf))

/-- `gold_finish`, also reducing powers of a sign variable `e` with `e ^ 2 = 1`. -/
scoped macro "gold_finish_sign " h:ident : tactic =>
  `(tactic| (rw [psi_eq] at *
             have hx := goldenRatio_sq
             have h0 := goldenRatio_ne_zero
             have h1' : 1 - φ ≠ 0 := by rw [← psi_eq]; exact goldenConj_ne_zero
             generalize φ = x at *
             field_simp
             ring_nf
             set_option linter.unusedSimpArgs false in
             simp only [gp2 hx, gp3 hx, gp4 hx, gp5 hx, gp6 hx, gp7 hx, gp8 hx, gp9 hx, gp10 hx,
               gp11 hx, gp12 hx, gp13 hx, gp14 hx, gp15 hx, gp16 hx, gp17 hx, gp18 hx, gp19 hx,
               gp20 hx, gp21 hx, gp22 hx, gp23 hx, gp24 hx, gp25 hx, gp26 hx, gp27 hx, gp28 hx,
               gp29 hx, gp30 hx, gp31 hx, gp32 hx, gp33 hx, gp34 hx, gp35 hx, gp36 hx, gp37 hx,
               gp38 hx, gp39 hx, gp40 hx, gp41 hx, gp42 hx, gp43 hx, gp44 hx, gp45 hx, gp46 hx,
               gp47 hx, gp48 hx, ep2 $h, ep3 $h, ep4 $h, ep5 $h, ep6 $h, ep7 $h, ep8 $h, ep9 $h,
               ep10 $h, ep11 $h, ep12 $h, ep13 $h, ep14 $h, ep15 $h, ep16 $h, ep17 $h, ep18 $h,
               ep19 $h, ep20 $h, ep21 $h, ep22 $h, ep23 $h, ep24 $h]
             ring_nf))

/-- `gold_finish`, also reducing powers of two sign variables. -/
scoped macro "gold_finish_sign2 " h:ident h':ident : tactic =>
  `(tactic| (rw [psi_eq] at *
             have hx := goldenRatio_sq
             have h0 := goldenRatio_ne_zero
             have h1' : 1 - φ ≠ 0 := by rw [← psi_eq]; exact goldenConj_ne_zero
             generalize φ = x at *
             field_simp
             ring_nf
             set_option linter.unusedSimpArgs false in
             simp only [gp2 hx, gp3 hx, gp4 hx, gp5 hx, gp6 hx, gp7 hx, gp8 hx, gp9 hx, gp10 hx,
               gp11 hx, gp12 hx, gp13 hx, gp14 hx, gp15 hx, gp16 hx, gp17 hx, gp18 hx, gp19 hx,
               gp20 hx, gp21 hx, gp22 hx, gp23 hx, gp24 hx, gp25 hx, gp26 hx, gp27 hx, gp28 hx,
               gp29 hx, gp30 hx, gp31 hx, gp32 hx, gp33 hx, gp34 hx, gp35 hx, gp36 hx, gp37 hx,
               gp38 hx, gp39 hx, gp40 hx, gp41 hx, gp42 hx, gp43 hx, gp44 hx, gp45 hx, gp46 hx,
               gp47 hx, gp48 hx, ep2 $h, ep3 $h, ep4 $h, ep5 $h, ep6 $h, ep7 $h, ep8 $h, ep9 $h,
               ep10 $h, ep11 $h, ep12 $h, ep13 $h, ep14 $h, ep15 $h, ep16 $h, ep17 $h, ep18 $h,
               ep19 $h, ep20 $h, ep21 $h, ep22 $h, ep23 $h, ep24 $h, ep2 $h', ep3 $h', ep4 $h',
               ep5 $h', ep6 $h', ep7 $h', ep8 $h', ep9 $h', ep10 $h', ep11 $h', ep12 $h', ep13 $h',
               ep14 $h', ep15 $h', ep16 $h', ep17 $h', ep18 $h', ep19 $h', ep20 $h', ep21 $h',
               ep22 $h', ep23 $h', ep24 $h']
             ring_nf))

set_option maxRecDepth 20000 in
/-- A sum of `2 n` consecutive products of two gibonacci sequences is `F_(2n)` times the sum of
its two middle products. -/
theorem sum_range_two_mul_gib_mul (X Y : ℤ → ℝ) (hX : ∀ j : ℤ, X (j + 2) = X (j + 1) + X j)
    (hY : ∀ j : ℤ, Y (j + 2) = Y (j + 1) + Y j) (x y : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), X (x + j) * Y (y + j) =
      (Nat.fib (2 * n) : ℝ) * (X (x + n - 1) * Y (y + n - 1) + X (x + n) * Y (y + n)) := by
  rw [sum_range_gib_mul X Y hX hY]
  have hF : (Nat.fib (2 * n) : ℝ) = (Int.fib (2 * (n : ℤ)) : ℝ) := by
    rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, Int.fib_natCast]
    norm_cast
  rw [hF]
  obtain ⟨A, B, hXb⟩ := gib_binet X hX
  obtain ⟨C, D, hYb⟩ := gib_binet Y hY
  push_cast
  rw [show 2 * (n : ℤ) = n + n by ring]
  simp only [hXb, hYb]
  gold_split
  gold_atom_sign (n : ℤ) e he
  gold_atom x
  gold_atom y
  gold_finish_sign he

theorem sum_mul_choose_pow (n : ℕ) (x : ℝ) :
    ∑ j ∈ range (n + 1), (j : ℝ) * (n.choose j : ℝ) * x ^ j = n * x * (1 + x) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have h : ∀ i ∈ range (m + 1), ((i + 1 : ℕ) : ℝ) * ((m + 1).choose (i + 1) : ℝ) * x ^ (i + 1) =
        ((m + 1 : ℕ) : ℝ) * x * (x ^ i * 1 ^ (m - i) * (m.choose i : ℝ)) := by
      intro i _
      have h' : ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) =
          ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m i
      rw [one_pow]
      linear_combination (-x ^ (i + 1)) * h'
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, add_comm 1 x, add_pow]

theorem binom_rec (f : ℕ → ℝ) (y : ℝ) (N : ℕ) :
    ∑ j ∈ range (N + 2 + 1), f j * ((N + 2 + j).choose (2 * j) : ℝ) * y ^ j =
      2 * ∑ j ∈ range (N + 1 + 1), f j * ((N + 1 + j).choose (2 * j) : ℝ) * y ^ j -
        ∑ j ∈ range (N + 1), f j * ((N + j).choose (2 * j) : ℝ) * y ^ j +
        y * ∑ j ∈ range (N + 1 + 1), f (j + 1) * ((N + 1 + j).choose (2 * j) : ℝ) * y ^ j := by
  have e1 : ∑ j ∈ range (N + 1 + 1), f j * ((N + 1 + j).choose (2 * j) : ℝ) * y ^ j =
      ∑ j ∈ range (N + 2 + 1), f j * ((N + 1 + j).choose (2 * j) : ℝ) * y ^ j := by
    rw [Finset.sum_range_succ _ (N + 2), Nat.choose_eq_zero_of_lt (by omega : N + 1 + (N + 2) <
      2 * (N + 2))]
    simp
  have e2 : ∑ j ∈ range (N + 1), f j * ((N + j).choose (2 * j) : ℝ) * y ^ j =
      ∑ j ∈ range (N + 2 + 1), f j * ((N + j).choose (2 * j) : ℝ) * y ^ j := by
    rw [Finset.sum_range_succ _ (N + 2), Finset.sum_range_succ _ (N + 1),
      Nat.choose_eq_zero_of_lt (by omega : N + (N + 2) < 2 * (N + 2)),
      Nat.choose_eq_zero_of_lt (by omega : N + (N + 1) < 2 * (N + 1))]
    simp
  have hterm : ∀ i : ℕ, f (i + 1) * ((N + 2 + (i + 1)).choose (2 * (i + 1)) : ℝ) * y ^ (i + 1) =
      2 * (f (i + 1) * ((N + 1 + (i + 1)).choose (2 * (i + 1)) : ℝ) * y ^ (i + 1)) -
        f (i + 1) * ((N + (i + 1)).choose (2 * (i + 1)) : ℝ) * y ^ (i + 1) +
        y * (f (i + 1) * ((N + 1 + i).choose (2 * i) : ℝ) * y ^ i) := by
    intro i
    have p1 := Nat.choose_succ_succ' (N + 2 + i) (2 * i + 1)
    have p2 := Nat.choose_succ_succ' (N + 1 + i) (2 * i)
    have p3 := Nat.choose_succ_succ' (N + 1 + i) (2 * i + 1)
    rw [show N + 2 + i + 1 = N + 2 + (i + 1) by ring, show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
      at p1
    rw [show N + 1 + i + 1 = N + 2 + i by ring, show 2 * i + 1 = 2 * i + 1 by ring] at p2
    rw [show N + 1 + i + 1 = N + 1 + (i + 1) by ring, show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
      at p3
    have p4 : N + 1 + (i + 1) = N + 2 + i := by ring
    have p5 : N + (i + 1) = N + 1 + i := by ring
    rw [p4, p5]
    rw [p4] at p3
    have q : ((N + 2 + (i + 1)).choose (2 * (i + 1)) : ℝ) =
        2 * ((N + 2 + i).choose (2 * (i + 1)) : ℝ) -
          ((N + 1 + i).choose (2 * (i + 1)) : ℝ) + ((N + 1 + i).choose (2 * i) : ℝ) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) p1
      have h2 := congrArg (fun t : ℕ => (t : ℝ)) p2
      have h3 := congrArg (fun t : ℕ => (t : ℝ)) p3
      push_cast at this h2 h3
      linear_combination this + h2 - h3
    rw [q]
    ring
  rw [e1, e2, Finset.sum_range_succ', Finset.sum_range_succ' _ (N + 2),
    Finset.sum_range_succ' (fun j => f j * ((N + j).choose (2 * j) : ℝ) * y ^ j) (N + 2),
    Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp
  ring

theorem p5_core (a b c s : ℝ) (hab : a * b = -s) (hs2 : s ^ 2 = 1) (hc : 5 * c ^ 2 = 1) (M : ℕ) :
    c * (a - b) * (s ^ M * ∑ j ∈ range (M + 1), ((M + j).choose (2 * j) : ℝ) *
        (s * (a + b) ^ 2) ^ j) = c * (a ^ (2 * M + 1) - b ^ (2 * M + 1)) ∧
    (c * (a - b)) ^ 3 * (s ^ M * ∑ j ∈ range (M + 1), (j : ℝ) * ((M + j).choose (2 * j) : ℝ) *
        (s * (a + b) ^ 2) ^ j) = 1 / 10 * ((2 * (M : ℝ) + 1) * (c * (a ^ 2 - b ^ 2)) *
        (a ^ (2 * M + 1) + b ^ (2 * M + 1)) - c * (a ^ (2 * M + 1) - b ^ (2 * M + 1)) * (a +
            b) ^ 2) := by
  induction M using Nat.twoStepInduction with
  | zero => simp; ring
  | one =>
    simp [Finset.sum_range_succ]
    constructor
    · linear_combination (c*s^2*(a - b)) * hab + (-c*(a - b)*(-a^2 - a*b - b^2 + s)) * hs2
    · linear_combination (c*(a - b)*(5*c^2*s^2 - 1)*(-a^2 - 3*a*b - b^2 + 2*s)/5) * hab +
        (-c*(a - b)*(-5*a^4*c^2 -
          5*a^3*b*c^2 - 5*a^2*b^2*c^2 - 5*a^2*c^2*s - 5*a*b^3*c^2 - 5*a*b*c^2*s - 5*b^4*c^2 -
          5*b^2*c^2*s + 10*c^2*s^2 + 10*c^2 - 2)/5) * hs2 + (c*(a - b)*(a^4 + a^3*b + a^2*b^2 +
          a^2*s + a*b^3 + a*b*s + b^4 + b^2*s - 2)/5) * hc
  | more N ih1 ih2 =>
    obtain ⟨h1, h3⟩ := ih1
    obtain ⟨h2, h4⟩ := ih2
    have rB := binom_rec (fun _ => 1) (s * (a + b) ^ 2) N
    have rT := binom_rec (fun j => (j : ℝ)) (s * (a + b) ^ 2) N
    simp only [one_mul, Nat.cast_add, Nat.cast_one, add_mul, Finset.sum_add_distrib] at rB rT
    rw [rT, rB]
    generalize ∑ j ∈ range (N + 1 + 1),
        ((N + 1 + j).choose (2 * j) : ℝ) * (s * (a + b) ^ 2) ^ j = B1
      at *
    generalize ∑ j ∈ range (N + 1), ((N + j).choose (2 * j) : ℝ) * (s * (a + b) ^ 2) ^ j = B0
      at *
    generalize ∑ j ∈ range (N + 1 + 1), (j : ℝ) * ((N + 1 + j).choose (2 * j) : ℝ) *
      (s * (a + b) ^ 2) ^ j = T1 at *
    generalize ∑ j ∈ range (N + 1), (j : ℝ) * ((N + j).choose (2 * j) : ℝ) *
      (s * (a + b) ^ 2) ^ j = T0 at *
    rw [show 2 * (N + 2) + 1 = 2 * N + 1 + 4 by ring, show 2 * (N + 1) + 1 = 2 * N + 1 + 2 by ring,
      pow_add a (2 * N + 1) 4, pow_add b (2 * N + 1) 4, pow_add a (2 * N + 1) 2,
      pow_add b (2 * N + 1) 2, pow_succ s N, pow_add s N 2] at *
    push_cast at *
    generalize a ^ (2 * N + 1) = A at *
    generalize b ^ (2 * N + 1) = Bv at *
    generalize s ^ N = S at *
    generalize (N : ℝ) = Nr at *
    constructor
    · linear_combination (s * (2 + s * (a + b) ^ 2)) * h2 - h1 + (-c*s^2*(-2*A*a^2 - A*a*b + A*s +
        Bv*a*b +
          2*Bv*b^2 - Bv*s)) * hab + (c*(A*a^4 - 2*A*a^2*s + A*s^2 + A - B0*S*a + B0*S*b - Bv*b^4 +
          2*Bv*b^2*s - Bv*s^2 - Bv)) * hs2
    · linear_combination (s * (2 + s * (a + b) ^ 2)) * h4 - h3 + (s * (s * (a +
        b) ^ 2) * (c * (a - b)) ^ 2) * h2 +
          (-c*(-2*A*Nr*a^4*s^2 - A*Nr*a^3*b + 2*A*Nr*a^2*b^2*s^2 + A*Nr*a^2*s + A*Nr*a*b^3*s^2 -
          2*A*Nr*a*b*s^3 + 2*A*Nr*a*b*s - A*Nr*b^2*s^3 + 2*A*Nr*s^4 - 2*A*Nr*s^2 - A*a^4*s^2 - A*a^4
          + 10*A*a^3*b*c^2*s^2 + 3*A*a^3*b*s^2 - 3*A*a^3*b + 5*A*a^2*b^2*s^2 - 10*A*a^2*c^2*s^3 -
          3*A*a^2*s^3 + 5*A*a^2*s - 5*A*a*b^3*c^2*s^2 + 2*A*a*b^3*s^2 - 5*A*a*b*s^3 + 4*A*a*b*s +
          5*A*b^2*c^2*s^3 - 2*A*b^2*s^3 + 5*A*s^4 - 4*A*s^2 - A - Bv*Nr*a^3*b*s^2 -
          2*Bv*Nr*a^2*b^2*s^2 + Bv*Nr*a^2*s^3 + Bv*Nr*a*b^3 + 2*Bv*Nr*a*b*s^3 - 2*Bv*Nr*a*b*s +
          2*Bv*Nr*b^4*s^2 - Bv*Nr*b^2*s - 2*Bv*Nr*s^4 + 2*Bv*Nr*s^2 + 5*Bv*a^3*b*c^2*s^2 -
          2*Bv*a^3*b*s^2 - 5*Bv*a^2*b^2*s^2 - 5*Bv*a^2*c^2*s^3 + 2*Bv*a^2*s^3 - 10*Bv*a*b^3*c^2*s^2
          - 3*Bv*a*b^3*s^2 + 3*Bv*a*b^3 + 5*Bv*a*b*s^3 - 4*Bv*a*b*s + Bv*b^4*s^2 + Bv*b^4 +
          10*Bv*b^2*c^2*s^3 + 3*Bv*b^2*s^3 - 5*Bv*b^2*s - 5*Bv*s^4 + 4*Bv*s^2 + Bv -
          15*S*T0*a*c^2*s^2 + 15*S*T0*a*c^2 + 15*S*T0*b*c^2*s^2 - 15*S*T0*b*c^2)/5) * hab +
          (c*(A*Nr*a^6 - 2*A*Nr*a^4*s + A*Nr*a^2 - A*Nr*b^2*s^2 - A*Nr*b^2 + 2*A*Nr*s^3 +
          5*A*a^6*c^2 + A*a^6 - A*a^4*s - 10*A*a^2*c^2*s^2 - 10*A*a^2*c^2 - 3*A*a^2*s^2 + 2*A*a^2 +
          5*A*b^2*c^2*s^2 + 5*A*b^2*c^2 - 2*A*b^2*s^2 - 2*A*b^2 + 5*A*s^3 + A*s + Bv*Nr*a^2*s^2 +
          Bv*Nr*a^2 - Bv*Nr*b^6 + 2*Bv*Nr*b^4*s - Bv*Nr*b^2 - 2*Bv*Nr*s^3 - 5*Bv*a^2*c^2*s^2 -
          5*Bv*a^2*c^2 + 2*Bv*a^2*s^2 + 2*Bv*a^2 - 5*Bv*b^6*c^2 - Bv*b^6 + Bv*b^4*s +
          10*Bv*b^2*c^2*s^2 + 10*Bv*b^2*c^2 + 3*Bv*b^2*s^2 - 2*Bv*b^2 - 5*Bv*s^3 - Bv*s -
          5*S*T0*a^3*c^2 - 15*S*T0*a*c^2*s + 5*S*T0*b^3*c^2 + 15*S*T0*b*c^2*s)/5) * hs2 + (c*(A*a^6
          - 2*A*a^2 + A*b^2 - Bv*a^2 - Bv*b^6 + 2*Bv*b^2)/5) * hc

theorem lucasUV_binet (prm : LucasSequenceParams) (hq : prm.q = -1) (α β : ℝ)
    (hs : α + β = prm.p) (hab : α * β = -1) (m : ℕ) :
    (lucasU prm m : ℝ) * (α - β) = α ^ m - β ^ m ∧ (lucasV prm m : ℝ) = α ^ m + β ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasU, lucasV]; norm_num
  | one => simp [lucasU, lucasV, ← hs]
  | more n ih1 ih2 =>
    have eU : lucasU prm (n + 2) = prm.p * lucasU prm (n + 1) - prm.q * lucasU prm n := rfl
    have eV : lucasV prm (n + 2) = prm.p * lucasV prm (n + 1) - prm.q * lucasV prm n := rfl
    rw [eU, eV, hq]
    push_cast
    rw [← hs]
    have hα : α ^ 2 = (α + β) * α + 1 := by linear_combination -hab
    have hβ : β ^ 2 = (α + β) * β + 1 := by linear_combination -hab
    constructor
    · linear_combination (α + β) * ih2.1 + ih1.1 - α ^ n * hα + β ^ n * hβ
    · linear_combination (α + β) * ih2.2 + ih1.2 - α ^ n * hα - β ^ n * hβ

theorem exists_roots_neg_one (P : ℤ) :
    ∃ α β : ℝ, α + β = P ∧ α * β = -1 ∧ α ≠ β := by
  have hD2 : √((P : ℝ) ^ 2 + 4) ^ 2 = (P : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hD0 : 0 < √((P : ℝ) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨((P : ℝ) + √((P : ℝ) ^ 2 + 4)) / 2, ((P : ℝ) - √((P : ℝ) ^ 2 + 4)) / 2, by ring,
    by linear_combination (-1 / 4) * hD2, fun h => ?_⟩
  linarith

end fibonacciFunctionIdentitiesClosed

open fibonacciFunctionIdentitiesClosed

@[expose] public section

/-- **Weighted binomial sums of Lucas and Fibonacci numbers with even step.** Let $F_m$ be the
Fibonacci numbers extended to all integers $m$ ($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$)
and $L_m = F_{m-1} + F_{m+1}$ the Lucas numbers. For every natural number $n$ and all integers
$k$, $r$ with $k$ even,
$$2 \sum_{j=0}^{n} j \binom{n}{j} L_{r+2kj} = 5 n L_k^{n-1} F_{r+nk} F_k + n L_k^n L_{r+nk}$$
and
$$2 \sum_{j=0}^{n} j \binom{n}{j} F_{r+2kj} = n L_k^{n-1} L_{r+nk} F_k + n L_k^n F_{r+nk}.$$

For $n = 0$ the exponent $n - 1$ is read as $0$; the term carrying it has the factor $n = 0$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 2
(`jis-2024-24.6.2-prop-2`). -/
public theorem lucas_fib_weighted_binomial_sum_even_step
    (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1))
    (n : ℕ) (k r : ℤ) (hk : Even k) :
    2 * ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (n.choose j : ℝ) * L (r + 2 * k * j) =
        5 * n * L k ^ (n - 1) * (Int.fib (r + n * k) : ℝ) * (Int.fib k : ℝ) +
          n * L k ^ n * L (r + n * k) ∧
      2 * ∑ j ∈ Finset.range (n + 1),
          (j : ℝ) * (n.choose j : ℝ) * (Int.fib (r + 2 * k * j) : ℝ) =
        n * L k ^ (n - 1) * L (r + n * k) * (Int.fib k : ℝ) +
          n * L k ^ n * (Int.fib (r + n * k) : ℝ) := by
  have hφ0 := goldenRatio_ne_zero
  have hψ0 := goldenConj_ne_zero
  have hLg : ∀ m : ℤ, L m = φ ^ m + ψ ^ m := by
    intro m
    rw [hL, fib_gold, fib_gold, zpow_sub₀ hφ0, zpow_sub₀ hψ0, zpow_add₀ hφ0, zpow_add₀ hψ0,
      zpow_one, zpow_one]
    rw [← one_sub_goldenConj] at *
    have hx := goldenRatio_sq
    generalize φ ^ m = a
    generalize (1 - φ) ^ m = b
    generalize φ = x at *
    field_simp
    ring_nf
    simp only [gp2 hx, gp3 hx, gp4 hx]
    ring_nf
  have hab : φ ^ k * ψ ^ k = 1 := by
    rw [← mul_zpow, goldenRatio_mul_goldenConj, hk.neg_one_zpow]
  have hsplit : ∀ x : ℝ, x ≠ 0 → ∀ j : ℕ,
      x ^ (r + 2 * k * (j : ℤ)) = x ^ r * ((x ^ k) ^ 2) ^ j := by
    intro x hx j
    rw [zpow_add₀ hx]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    push_cast
    ring
  have h5 : (2 * φ - 1) ^ 2 = 5 := by
    linear_combination 4 * goldenRatio_sq
  cases n with
  | zero => simp
  | succ m =>
    have hsplit2 : ∀ x : ℝ,
        x ≠ 0 → x ^ (r + ((m + 1 : ℕ) : ℤ) * k) = x ^ r * (x ^ k) ^ (m + 1) := by
      intro x hx
      rw [zpow_add₀ hx, mul_comm ((m + 1 : ℕ) : ℤ) k, zpow_mul, zpow_natCast]
    have key : ∀ c x : ℝ, ∑ j ∈ range (m + 1 + 1), (j : ℝ) * ((m + 1).choose j : ℝ) * (c * x ^ j) =
        c * (((m + 1 : ℕ) : ℝ) * x * (1 + x) ^ m) := by
      intro c x
      have := sum_mul_choose_pow (m + 1) x
      rw [Nat.add_sub_cancel] at this
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hS1 : ∑ j ∈ range (m + 1 + 1), (j : ℝ) * ((m + 1).choose j : ℝ) * L (r + 2 * k * j) =
        φ ^ r * (((m + 1 : ℕ) : ℝ) * (φ ^ k) ^ 2 * (1 + (φ ^ k) ^ 2) ^ m) +
          ψ ^ r * (((m + 1 : ℕ) : ℝ) * (ψ ^ k) ^ 2 * (1 + (ψ ^ k) ^ 2) ^ m) := by
      rw [← key, ← key, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hLg, hsplit φ hφ0, hsplit ψ hψ0]
      ring
    have hS2 : ∑ j ∈ range (m + 1 + 1),
        (j : ℝ) * ((m + 1).choose j : ℝ) * (Int.fib (r + 2 * k * j) : ℝ) =
        ((2 * φ - 1) / 5 * φ ^ r) * (((m + 1 : ℕ) : ℝ) * (φ ^ k) ^ 2 * (1 + (φ ^ k) ^ 2) ^ m) -
          ((2 * φ - 1) / 5 * ψ ^ r) *
            (((m + 1 : ℕ) : ℝ) * (ψ ^ k) ^ 2 * (1 + (ψ ^ k) ^ 2) ^ m) := by
      rw [← key, ← key, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fib_gold, hsplit φ hφ0, hsplit ψ hψ0]
      ring
    rw [hS1, hS2]
    simp only [hLg, fib_gold, hsplit2 φ hφ0, hsplit2 ψ hψ0, Nat.add_sub_cancel]
    have h1a : 1 + (φ ^ k) ^ 2 = φ ^ k * (φ ^ k + ψ ^ k) := by linear_combination -hab
    have h1b : 1 + (ψ ^ k) ^ 2 = ψ ^ k * (φ ^ k + ψ ^ k) := by linear_combination -hab
    rw [h1a, h1b, mul_pow, mul_pow]
    generalize φ ^ k = a at *
    generalize ψ ^ k = b at *
    generalize φ ^ r = P
    generalize ψ ^ r = Q
    push_cast
    constructor
    · linear_combination (-(m + 1) * (a + b) ^ m * (P * a ^ (m + 1) - Q * b ^ (m +
        1)) * (a - b) / 5) * h5
    · ring

/-- **Telescoping sums of Lucas numbers over Fibonacci squares plus one.** Let $F_m$ denote the
Fibonacci numbers and $L_m$ the Lucas numbers ($L_0 = 2$, $L_1 = 1$, $L_{m+2} = L_{m+1} + L_m$).
For every natural number $n$,
$$\sum_{k=1}^{n} \frac{L_{2k+1}}{F_{2k+1}^2 + 1} = \frac{3}{2} - \frac{L_{2n+2}}{F_{2n+2}^2 + 1}$$
and
$$\sum_{k=1}^{n} \frac{L_{2k+1}}{L_{2k} L_{2k+2}} \cdot
\frac{(F_{2k}^2 + 1)(F_{2k+2}^2 + 1)}{F_{2k+1}^2 + 1} =
\frac{F_{2n+2}^2 + 1}{L_{2n+2}} - \frac{2}{3},$$
and the real series $\sum_{k \ge 1} L_{2k+1} / (F_{2k+1}^2 + 1)$ has sum $3/2$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 4
(`jis-2024-24.6.2-prop-4`). -/
public theorem sum_lucas_div_fib_sq_add_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
          (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1) =
        3 / 2 - (lucasNumber (2 * (n + 1)) : ℝ) / ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1) ∧
      ∑ k ∈ Finset.Icc 1 n,
          (lucasNumber (2 * k + 1) : ℝ) /
              ((lucasNumber (2 * k) : ℝ) * (lucasNumber (2 * k + 2) : ℝ)) *
            (((Nat.fib (2 * k) : ℝ) ^ 2 + 1) * ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
              ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1)) =
        ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1) / (lucasNumber (2 * n + 2) : ℝ) - 2 / 3 ∧
      HasSum (fun k : ℕ => (lucasNumber (2 * (k + 1) + 1) : ℝ) /
        ((Nat.fib (2 * (k + 1) + 1) : ℝ) ^ 2 + 1)) (3 / 2) := by
  set L : ℤ → ℝ := fun m => (Int.fib (m - 1) : ℝ) + Int.fib (m + 1) with hLdef
  have hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1) := fun m => rfl
  have hLn : ∀ m : ℕ, (lucasNumber m : ℝ) = L m := fun m => lucas_int m
  have hFn : ∀ m : ℕ, (Nat.fib m : ℝ) = (Int.fib (m : ℤ) : ℝ) := fun m => by
    rw [Int.fib_natCast]; push_cast; rfl
  have t1 : ∀ k : ℕ, (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1) =
      (lucasNumber (2 * k) : ℝ) / ((Nat.fib (2 * k) : ℝ) ^ 2 + 1) -
        (lucasNumber (2 * k + 2) : ℝ) / ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) := by
    intro k
    have := (lucas_div_fib_sq_add_one_telescoping L hL k).1
    simp only [hLn, hFn]
    push_cast
    exact this
  have t2 : ∀ k : ℕ, (lucasNumber (2 * k + 1) : ℝ) /
        ((lucasNumber (2 * k) : ℝ) * (lucasNumber (2 * k + 2) : ℝ)) *
        (((Nat.fib (2 * k) : ℝ) ^ 2 + 1) * ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) /
          ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1)) =
      ((Nat.fib (2 * k + 2) : ℝ) ^ 2 + 1) / (lucasNumber (2 * k + 2) : ℝ) -
        ((Nat.fib (2 * k) : ℝ) ^ 2 + 1) / (lucasNumber (2 * k) : ℝ) := by
    intro k
    have := (lucas_div_fib_sq_add_one_telescoping L hL k).2
    simp only [hLn, hFn]
    push_cast
    exact this
  have l2 : (lucasNumber 2 : ℝ) = 3 := by norm_num [lucasNumber]
  have part1 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n,
      (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1) =
        3 / 2 - (lucasNumber (2 * (n + 1)) : ℝ) / ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1) := by
    intro n
    induction n with
    | zero => simp [l2]; norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, t1 (n + 1),
        show 2 * (n + 1) + 2 = 2 * (n + 1 + 1) by ring]
      ring
  refine ⟨part1 n, ?_, ?_⟩
  · induction n with
    | zero => simp [l2]; norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, t2 (n + 1),
        show 2 * (n + 1) + 2 = 2 * (n + 1 + 1) by ring]
      ring_nf
  · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (lucasNumber (2 * (k + 1) + 1) : ℝ) /
        ((Nat.fib (2 * (k + 1) + 1) : ℝ) ^ 2 + 1) =
          3 / 2 - (lucasNumber (2 * (N + 1)) : ℝ) / ((Nat.fib (2 * (N + 1)) : ℝ) ^ 2 + 1) := by
      intro N
      rw [← part1 N, Finset.range_eq_Ico, Finset.sum_Ico_add' (f := fun k : ℕ =>
        (lucasNumber (2 * k + 1) : ℝ) / ((Nat.fib (2 * k + 1) : ℝ) ^ 2 + 1))]
      rfl
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
    simp only [hpart]
    have hle : ∀ m : ℕ, (lucasNumber (m + 1) : ℝ) ≤ 3 * Nat.fib (m + 1) := by
      intro m
      rw [lucas_int]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_assoc,
        show (1 : ℤ) + 1 = 2 by norm_num]
      have e1 : (Int.fib ((m : ℤ) + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
        rw [Int.fib_add_two, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.fib_natCast, Int.fib_natCast]
        push_cast; ring
      rw [e1, Int.fib_natCast]
      have : (Nat.fib m : ℝ) ≤ Nat.fib (m + 1) := by exact_mod_cast Nat.fib_mono (Nat.le_succ m)
      push_cast
      linarith
    have hF : Filter.Tendsto (fun N : ℕ => (Nat.fib (2 * (N + 1)) : ℝ)) Filter.atTop
        Filter.atTop := by
      have hs := Nat.fib_add_two_strictMono.tendsto_atTop
      have h2 : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.const_mul_atTop' (by norm_num)
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hs.comp h2)
      refine this.congr fun N => ?_
      simp [Function.comp, show 2 * (N + 1) = 2 * N + 2 by ring]
    have hlim : Filter.Tendsto (fun N : ℕ => (lucasNumber (2 * (N + 1)) : ℝ) /
        ((Nat.fib (2 * (N + 1)) : ℝ) ^ 2 + 1)) Filter.atTop (nhds 0) := by
      have hup : Filter.Tendsto (fun N : ℕ => 3 / (Nat.fib (2 * (N + 1)) : ℝ)) Filter.atTop
          (nhds 0) := tendsto_const_nhds.div_atTop hF
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun N => by positivity) (fun N => ?_)
      have hpos : (0 : ℝ) < Nat.fib (2 * (N + 1)) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      have h3 := hle (2 * N + 1)
      rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring] at h3
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub hlim

/-- **Binomial sum with even powers of a Lucas number.** Let $F_m$ and $L_m$ denote the Fibonacci
and Lucas numbers. For all natural numbers $k$ and $n$,
$$
F_k^3 \sum_{j=0}^{n} (-1)^{(k+1)(n+j)}\, j \binom{n+j}{2j} L_k^{2j}
= \frac{1}{10} \left((2n+1) F_{2k} L_{(2n+1)k} - F_{(2n+1)k} L_k^2\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 5
(`jis-2024-24.6.2-prop-5`). -/
public theorem fib_cube_mul_sum_choose_lucas_pow (k n : ℕ) :
    (Nat.fib k : ℝ) ^ 3 * ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ ((k + 1) * (n + j)) * j * ((n + j).choose (2 * j) : ℝ) *
          (lucasNumber k : ℝ) ^ (2 * j) =
      1 / 10 * ((2 * n + 1) * (Nat.fib (2 * k) : ℝ) * (lucasNumber ((2 * n + 1) * k) : ℝ) -
        (Nat.fib ((2 * n + 1) * k) : ℝ) * (lucasNumber k : ℝ) ^ 2) := by
  have hab : φ ^ k * ψ ^ k = -((-1 : ℝ) ^ (k + 1)) := by
    rw [← mul_pow, goldenRatio_mul_goldenConj, pow_succ]; ring
  have hs2 : ((-1 : ℝ) ^ (k + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hc : 5 * ((2 * φ - 1) / 5) ^ 2 = 1 := by
    linear_combination (4 / 5) * goldenRatio_sq
  have core := (p5_core (φ ^ k) (ψ ^ k) ((2 * φ - 1) / 5) ((-1) ^ (k + 1)) hab hs2 hc n).2
  have hF : ∀ m, (Nat.fib m : ℝ) = (2 * φ - 1) / 5 * (φ ^ m - ψ ^ m) := fun m => by
    rw [fibN_gold]; ring
  have hsum : ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ ((k + 1) * (n + j)) * j * ((n + j).choose (2 * j) : ℝ) *
          (lucasNumber k : ℝ) ^ (2 * j) =
      ((-1 : ℝ) ^ (k + 1)) ^ n * ∑ j ∈ Finset.range (n + 1), (j : ℝ) *
        ((n + j).choose (2 * j) : ℝ) * ((-1) ^ (k + 1) * (φ ^ k + ψ ^ k) ^ 2) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, pow_add, lucas_gold, pow_mul, mul_pow]
    ring
  rw [hsum, hF k, hF (2 * k), hF ((2 * n + 1) * k), lucas_gold, lucas_gold, pow_mul' φ 2 k,
    pow_mul' ψ 2 k, pow_mul' φ (2 * n + 1) k, pow_mul' ψ (2 * n + 1) k]
  exact core

/-- **Ten times a Fibonacci cube divides a Fibonacci–Lucas combination.** Let $F_m$ denote the
Fibonacci numbers and $L_m$ the Lucas numbers. For all natural numbers $k$ and $n$, the integer
$10 F_k^3$ divides $(2n+1) F_{2k} L_{(2n+1)k} - F_{(2n+1)k} L_k^2$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 6
(`jis-2024-24.6.2-prop-6`). -/
public theorem ten_mul_fib_cube_dvd (k n : ℕ) :
    10 * (Nat.fib k : ℤ) ^ 3 ∣
      (2 * n + 1) * (Nat.fib (2 * k) : ℤ) * (lucasNumber ((2 * n + 1) * k) : ℤ) -
        (Nat.fib ((2 * n + 1) * k) : ℤ) * (lucasNumber k : ℤ) ^ 2 := by
  have h := fib_cube_mul_sum_choose_lucas_pow k n
  refine ⟨∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ ((k + 1) * (n + j)) * j *
    ((n + j).choose (2 * j) : ℤ) * (lucasNumber k : ℤ) ^ (2 * j), ?_⟩
  have : (((2 * n + 1) * (Nat.fib (2 * k) : ℤ) * (lucasNumber ((2 * n + 1) * k) : ℤ) -
      (Nat.fib ((2 * n + 1) * k) : ℤ) * (lucasNumber k : ℤ) ^ 2 : ℤ) : ℝ) =
      ((10 * (Nat.fib k : ℤ) ^ 3 * ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ ((k + 1) * (n + j)) *
        j * ((n + j).choose (2 * j) : ℤ) * (lucasNumber k : ℤ) ^ (2 * j) : ℤ) : ℝ) := by
    push_cast
    linear_combination (-10) * h
  exact_mod_cast this

/-- **Cubic gibonacci identity from Candido's identity.** Let $G : \mathbb{Z} \to \mathbb{R}$ be
a gibonacci sequence, that is, $G_{j+2} = G_{j+1} + G_j$ for every integer $j$. Then for every
integer $k$,

$$
G_k^2 \bigl(G_{k+1} (G_{k+2} + G_k) + G_{k+2} (G_{k+3} + G_{k+1}) -
G_k (G_{k+1} + G_{k-1})\bigr) +
G_{k+1}^2 \bigl(G_k (G_{k+1} + G_{k-1}) + G_{k+2} (G_{k+3} + G_{k+1}) -
G_{k+1} (G_{k+2} + G_k)\bigr) +
G_{k+2}^2 \bigl(G_k (G_{k+1} + G_{k-1}) + G_{k+1} (G_{k+2} + G_k) -
G_{k+2} (G_{k+3} + G_{k+1})\bigr) = 0.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 7
(`jis-2024-24.6.2-prop-7`). -/
public theorem gibonacci_candido_derivative_identity
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (k : ℤ) :
    G k ^ 2 * (G (k + 1) * (G (k + 2) + G k) + G (k + 2) * (G (k + 3) + G (k + 1)) -
          G k * (G (k + 1) + G (k - 1))) +
        G (k + 1) ^ 2 * (G k * (G (k + 1) + G (k - 1)) +
          G (k + 2) * (G (k + 3) + G (k + 1)) - G (k + 1) * (G (k + 2) + G k)) +
        G (k + 2) ^ 2 * (G k * (G (k + 1) + G (k - 1)) +
          G (k + 1) * (G (k + 2) + G k) - G (k + 2) * (G (k + 3) + G (k + 1))) = 0 := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  simp only [hGb]
  gold_split
  gold_atom k
  gold_finish

/-- **Companion of Melham's sum-of-squares identity for gibonacci sequences.** Let
$G : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$, satisfy $G_{j+2} = G_{j+1} + G_j$ for
every integer $j$, and let $F_m$ be the Fibonacci numbers. Then for every natural number $n$ and
every integer $k$ (the sums below are empty when $n = 0$),
$$
6 \Bigl(\sum_{j=0}^{2n-1} G_{j+k}^2\Bigr)
\Bigl(\sum_{j=0}^{2n-1} G_{j+k} (G_{j+k+1} + G_{j+k-1})\Bigr) =
F_{2n}^2 \bigl(G_{k+n-2}^3 (G_{k+n-1} + G_{k+n-3}) + 4 G_{k+n-1}^3 (G_{k+n} + G_{k+n-2}) +
4 G_{k+n}^3 (G_{k+n+1} + G_{k+n-1}) + G_{k+n+1}^3 (G_{k+n+2} + G_{k+n})\bigr).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 8
(`jis-2024-24.6.2-prop-8`). -/
public theorem gibonacci_sum_sq_mul_sum_lucas_like
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (n : ℕ) (k : ℤ) :
    6 * (∑ j ∈ Finset.range (2 * n), G (j + k) ^ 2) *
        (∑ j ∈ Finset.range (2 * n), G (j + k) * (G (j + k + 1) + G (j + k - 1))) =
      (Nat.fib (2 * n) : ℝ) ^ 2 *
        (G (k + n - 2) ^ 3 * (G (k + n - 1) + G (k + n - 3)) +
          4 * G (k + n - 1) ^ 3 * (G (k + n) + G (k + n - 2)) +
          4 * G (k + n) ^ 3 * (G (k + n + 1) + G (k + n - 1)) +
          G (k + n + 1) ^ 3 * (G (k + n + 2) + G (k + n))) := by
  set H : ℤ → ℝ := fun m => G (m + 1) + G (m - 1) with hHdef
  have hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j := by
    intro j
    simp only [hHdef]
    rw [show j + 2 + 1 = (j + 1) + 2 by ring, show j + 2 - 1 = (j - 1) + 2 by ring, hG, hG,
      show j + 1 + 1 = j + 2 by ring, show j - 1 + 1 = j by ring, show j + 1 - 1 = j by ring]
    ring
  have e1 : ∑ j ∈ Finset.range (2 * n), G (j + k) ^ 2 =
      ∑ j ∈ Finset.range (2 * n), G (k + j) * G (k + j) := by
    refine Finset.sum_congr rfl fun j _ => ?_; rw [add_comm, sq]
  have e2 : ∑ j ∈ Finset.range (2 * n), G (j + k) * (G (j + k + 1) + G (j + k - 1)) =
      ∑ j ∈ Finset.range (2 * n), G (k + j) * H (k + j) := by
    refine Finset.sum_congr rfl fun j _ => ?_; rw [add_comm (j : ℤ) k]
  rw [e1, e2, sum_range_two_mul_gib_mul _ _ hG hG, sum_range_two_mul_gib_mul _ _ hG hH]
  simp only [hHdef]
  have p1 := gib_succ G hG (k + n)
  have p2 := gib_succ G hG (k + n + 1)
  have m2 := gib_pred G hG (k + n)
  have m3 := gib_pred G hG (k + n - 1)
  rw [show k + ↑n + 1 - 1 = k + n by ring, show k + ↑n + 1 + 1 = k + n + 2 by ring] at p2
  rw [show k + ↑n - 1 - 2 = k + n - 3 by ring, show k + ↑n - 1 - 1 = k + n - 2 by ring] at m3
  simp only [show k + ↑n - 1 - 1 = k + ↑n - 2 by ring, show k + ↑n - 1 + 1 = k + ↑n by ring]
  rw [p2, m3, p1, m2]
  ring

/-- **Derivative form of the Gelin–Cesàro identity for generalized Fibonacci sequences.** Let
$p$ be a real number, let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$
for every integer $j$, and put $\gamma_W = (p W_0 W_1 + W_0^2 - W_1^2)(p^2 - 1)$. Then for every
integer $k$,

$$
(W_{k-1} + W_{k-3}) W_{k-1} W_{k+1} W_{k+2} + W_{k-2} (W_k + W_{k-2}) W_{k+1} W_{k+2} +
W_{k-2} W_{k-1} (W_k + W_{k+2}) W_{k+2} + W_{k-2} W_{k-1} W_{k+1} (W_{k+3} + W_{k+1}) =
2 W_k (W_{k+1} + W_{k-1}) \bigl(2 W_k^2 + (-1)^k \gamma_W\bigr).
$$

This is the derivative form of the Horadam–Shannon Gelin–Cesàro identity. The paper's standing
assumption $p \ne 0$ is not needed.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 9
(`jis-2024-24.6.2-prop-9`). -/
public theorem generalized_fibonacci_gelin_cesaro_derivative
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (k : ℤ) :
    (W (k - 1) + W (k - 3)) * W (k - 1) * W (k + 1) * W (k + 2) +
        W (k - 2) * (W k + W (k - 2)) * W (k + 1) * W (k + 2) +
        W (k - 2) * W (k - 1) * (W k + W (k + 2)) * W (k + 2) +
        W (k - 2) * W (k - 1) * W (k + 1) * (W (k + 3) + W (k + 1)) =
      2 * W k * (W (k + 1) + W (k - 1)) *
        (2 * W k ^ 2 + (-1 : ℝ) ^ k *
          ((p * W 0 * W 1 + W 0 ^ 2 - W 1 ^ 2) * (p ^ 2 - 1))) := by
  have hinv : ∀ k : ℤ, (-1 : ℝ) ^ k * (W 1 ^ 2 - p * W 0 * W 1 - W 0 ^ 2) =
      W (k + 1) ^ 2 - p * W k * W (k + 1) - W k ^ 2 := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one₀ (by norm_num), show (i : ℤ) + 1 + 1 = i + 2 by ring, hW i]
      linear_combination -ih
    | pred i ih =>
      have e := hW (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 2 = -i + 1 by ring, show -(i : ℤ) - 1 + 1 = -i by ring] at e
      rw [zpow_sub_one₀ (by norm_num), show -(i : ℤ) - 1 + 1 = -i by ring]
      have : W (-(i : ℤ) - 1) = W (-i + 1) - p * W (-i) := by linarith
      rw [this]
      field_simp
      linear_combination -ih
  have hm1 : W (k - 1) = W (k + 1) - p * W k := by
    have := hW (k - 1); rw [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at this
    linarith
  have hm2 : W (k - 2) = W k - p * W (k - 1) := by
    have := hW (k - 2); rw [show k - 2 + 2 = k by ring, show k - 2 + 1 = k - 1 by ring] at this
    linarith
  have hm3 : W (k - 3) = W (k - 1) - p * W (k - 2) := by
    have := hW (k - 3)
    rw [show k - 3 + 2 = k - 1 by ring, show k - 3 + 1 = k - 2 by ring] at this
    linarith
  have h2 : W (k + 2) = p * W (k + 1) + W k := hW k
  have h3 : W (k + 3) = p * W (k + 2) + W (k + 1) := by
    have := hW (k + 1); rwa [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at this
  rw [h3, h2, hm3, hm2, hm1]
  linear_combination (-2 * W k * (p - 1) * (p + 1) * (p * W k - 2 * W (k + 1))) * hinv k

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in -- the Lucas half expands a large Binet identity
/-- **Alternating Fibonacci and Lucas sums from the Gelin–Cesàro identity.** Let $F_m$ and $L_m$
denote the Fibonacci and Lucas numbers. For every natural number $n$,
$$
\sum_{k=1}^{n} \frac{(-1)^{k-1} F_{k+2}^2 F_{2k+4}}{F_{k+2}^4 - 1}
= \frac{5}{6} + \frac{(-1)^{n+1}}{2} \left(\frac{F_{2n+3}}{F_{n+1} F_{n+2}} -
\frac{F_{2n+5}}{F_{n+2} F_{n+3}} + \frac{F_{2n+7}}{F_{n+3} F_{n+4}}\right)
$$
and
$$
\sum_{k=1}^{n} \frac{(-1)^{k-1} L_{k+2}^2 F_{2k+4}}{L_{k+2}^4 - 25}
= \frac{5}{14} + \frac{(-1)^{n+1}}{2} \left(\frac{F_{2n+3}}{L_{n+1} L_{n+2}} -
\frac{F_{2n+5}}{L_{n+2} L_{n+3}} + \frac{F_{2n+7}}{L_{n+3} L_{n+4}}\right).
$$

The source's limiting cases are not included: the absolute values of the summands tend to
$\sqrt{5}$ and $1/\sqrt{5}$, so the summands do not tend to $0$ and neither series converges.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 10
(`jis-2024-24.6.2-prop-10`). -/
public theorem alternating_sum_fib_sq_fib_div_fib_pow_four_sub (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (Nat.fib (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((Nat.fib (k + 2) : ℝ) ^ 4 - 1) =
        5 / 6 + (-1 : ℝ) ^ (n + 1) / 2 *
          ((Nat.fib (2 * n + 3) : ℝ) / ((Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 2) : ℝ)) -
            (Nat.fib (2 * n + 5) : ℝ) / ((Nat.fib (n + 2) : ℝ) * (Nat.fib (n + 3) : ℝ)) +
            (Nat.fib (2 * n + 7) : ℝ) / ((Nat.fib (n + 3) : ℝ) * (Nat.fib (n + 4) : ℝ))) ∧
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) * (lucasNumber (k + 2) : ℝ) ^ 2 *
          (Nat.fib (2 * k + 4) : ℝ) / ((lucasNumber (k + 2) : ℝ) ^ 4 - 25) =
        5 / 14 + (-1 : ℝ) ^ (n + 1) / 2 *
          ((Nat.fib (2 * n + 3) : ℝ) /
              ((lucasNumber (n + 1) : ℝ) * (lucasNumber (n + 2) : ℝ)) -
            (Nat.fib (2 * n + 5) : ℝ) /
              ((lucasNumber (n + 2) : ℝ) * (lucasNumber (n + 3) : ℝ)) +
            (Nat.fib (2 * n + 7) : ℝ) /
              ((lucasNumber (n + 3) : ℝ) * (lucasNumber (n + 4) : ℝ))) := by
  have hF1 : ∀ m : ℕ, (0 : ℝ) < Nat.fib (m + 1) := fun m => by
    exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos m)
  have hF3 : ∀ m : ℕ, (2 : ℝ) ≤ Nat.fib (m + 3) := fun m => by
    have h : Nat.fib 3 ≤ Nat.fib (m + 3) := Nat.fib_mono (by omega)
    rw [show Nat.fib 3 = 2 by rfl] at h
    exact_mod_cast h
  have hL1 : ∀ m : ℕ, (0 : ℝ) < lucasNumber (m + 1) := fun m => by
    rw [lucas_int]; push_cast
    rw [add_sub_cancel_right, Int.fib_natCast, show (m : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) by
      push_cast; ring, Int.fib_natCast]
    push_cast
    have := hF1 (m + 1)
    positivity
  have hL3 : ∀ m : ℕ, (4 : ℝ) ≤ lucasNumber (m + 3) := fun m => by
    rw [lucas_int]; push_cast
    rw [show (m : ℤ) + 3 - 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring, Int.fib_natCast,
      show (m : ℤ) + 3 + 1 = ((m + 4 : ℕ) : ℤ) by push_cast; ring, Int.fib_natCast]
    have h2 : Nat.fib 2 ≤ Nat.fib (m + 2) := Nat.fib_mono (by omega)
    have h4 : Nat.fib 4 ≤ Nat.fib (m + 4) := Nat.fib_mono (by omega)
    rw [show Nat.fib 2 = 1 by rfl] at h2
    have h4' : 3 ≤ Nat.fib (m + 4) := by rwa [show Nat.fib 4 = 3 by rfl] at h4
    have : (1 : ℝ) ≤ Nat.fib (m + 2) := by exact_mod_cast h2
    have : (3 : ℝ) ≤ Nat.fib (m + 4) := by exact_mod_cast h4'
    push_cast; linarith
  constructor
  · induction n with
    | zero => norm_num [Nat.fib_add_two]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [show n + 1 + 2 = n + 3 by ring, show n + 1 - 1 = n by omega,
        show 2 * (n + 1) + 4 = 2 * n + 6 by ring, show 2 * (n + 1) + 3 = 2 * n + 5 by ring,
        show 2 * (n + 1) + 5 = 2 * n + 7 by ring, show 2 * (n + 1) + 7 = 2 * n + 9 by ring,
        show n + 1 + 1 = n + 2 by ring, show n + 1 + 3 = n + 4 by ring,
        show n + 1 + 4 = n + 5 by ring]
      have d1 := hF1 n
      have d2 := hF1 (n + 1)
      have d3 := hF1 (n + 2)
      have d4 := hF1 (n + 3)
      have d5 := hF1 (n + 4)
      have d6 : (Nat.fib (n + 3) : ℝ) ^ 4 - 1 ≠ 0 := by
        have h := pow_le_pow_left₀ (by norm_num) (hF3 n) 4
        norm_num at h
        linarith
      field_simp
      simp only [fibN_gold, pow_add, pow_mul']
      gold_atom_sign_nat n e he
      gold_finish_sign he
  · induction n with
    | zero => norm_num [Nat.fib_add_two, lucasNumber]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [show n + 1 + 2 = n + 3 by ring, show n + 1 - 1 = n by omega,
        show 2 * (n + 1) + 4 = 2 * n + 6 by ring, show 2 * (n + 1) + 3 = 2 * n + 5 by ring,
        show 2 * (n + 1) + 5 = 2 * n + 7 by ring, show 2 * (n + 1) + 7 = 2 * n + 9 by ring,
        show n + 1 + 1 = n + 2 by ring, show n + 1 + 3 = n + 4 by ring,
        show n + 1 + 4 = n + 5 by ring]
      have d1 := hL1 n
      have d2 := hL1 (n + 1)
      have d3 := hL1 (n + 2)
      have d4 := hL1 (n + 3)
      have d5 := hL1 (n + 4)
      have d6 : (lucasNumber (n + 3) : ℝ) ^ 4 - 25 ≠ 0 := by
        have h := pow_le_pow_left₀ (by norm_num) (hL3 n) 4
        norm_num at h
        linarith
      field_simp
      simp only [fibN_gold, lucas_gold, pow_add, pow_mul']
      gold_atom_sign_nat n e he
      gold_finish_sign he

/-- **Reciprocal series of Lucas sequences with doubling subscripts.** Let $P \ne 0$ be an
integer and let $U_m = U_m(P, -1)$ and $V_m = V_m(P, -1)$ be the Lucas sequences with parameters
$(P, -1)$, so $U_0 = 0$, $U_1 = 1$, $V_0 = 2$, $V_1 = P$, and both satisfy
$X_{m+2} = P X_{m+1} + X_m$. For every integer $k \ge 1$ and every integer $n \ge 1$,
$$\sum_{j=0}^{n} \frac{2^j V_{k 2^j}}{U_{k 2^j}^2} = \frac{2(-1)^k + V_k}{U_k^2} +
\frac{2(1 - (-1)^k) V_{2k}}{U_{2k}^2} - \frac{2^{n+1}}{U_{k 2^n}^2},$$
and the real series $\sum_{j \ge 0} 2^j V_{k 2^j} / U_{k 2^j}^2$ has sum
$$\frac{2(-1)^k + V_k}{U_k^2} + \frac{2(1 - (-1)^k) V_{2k}}{U_{2k}^2}.$$

The paper's real parameter $p$ is restricted here to integers $P$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 12
(`jis-2024-24.6.2-prop-12`). -/
public theorem sum_two_pow_lucasV_div_lucasU_sq_doubling
    (P : ℤ) (hP : P ≠ 0) (k : ℕ) (hk : 0 < k) :
    (∀ n : ℕ, 0 < n →
      ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j *
          (lucasV ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) ^ 2 =
        ((-1 : ℝ) ^ k * 2 + (lucasV ⟨P, -1, by norm_num⟩ k : ℝ)) /
            (lucasU ⟨P, -1, by norm_num⟩ k : ℝ) ^ 2 +
          2 * (1 - (-1 : ℝ) ^ k) * (lucasV ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) ^ 2 -
          (2 : ℝ) ^ (n + 1) / (lucasU ⟨P, -1, by norm_num⟩ (k * 2 ^ n) : ℝ) ^ 2) ∧
      HasSum (fun j : ℕ => (2 : ℝ) ^ j *
          (lucasV ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) ^ 2)
        (((-1 : ℝ) ^ k * 2 + (lucasV ⟨P, -1, by norm_num⟩ k : ℝ)) /
            (lucasU ⟨P, -1, by norm_num⟩ k : ℝ) ^ 2 +
          2 * (1 - (-1 : ℝ) ^ k) * (lucasV ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) ^ 2) := by
  set prm : LucasSequenceParams := ⟨P, -1, by norm_num⟩ with hprm
  obtain ⟨α, β, hs, hab, hne⟩ := exists_roots_neg_one P
  have hD : α - β ≠ 0 := sub_ne_zero.mpr hne
  have hB := lucasUV_binet prm rfl α β hs hab
  have hu : ∀ m, (lucasU prm m : ℝ) = (α ^ m - β ^ m) / (α - β) := fun m =>
    eq_div_of_mul_eq hD (hB m).1
  have hv : ∀ m, (lucasV prm m : ℝ) = α ^ m + β ^ m := fun m => (hB m).2
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hne0 : ∀ m, 0 < m → (lucasU prm m : ℝ) ≠ 0 := by
    intro m hm h
    rw [hu, div_eq_zero_iff, or_iff_left hD, sub_eq_zero] at h
    have h2 : (α ^ 2) ^ (2 * m) = 1 := by
      have e : (α ^ 2) ^ (2 * m) = (α ^ m * β ^ m) ^ 2 := by rw [← h]; ring
      rw [e, ← mul_pow, hab, ← pow_mul, Even.neg_one_pow ⟨m, by ring⟩]
    rw [pow_eq_one_iff_of_nonneg (sq_nonneg α) (by omega)] at h2
    have : β = -α := by linear_combination -β * h2 + α * hab
    apply hP'
    rw [← hs, this]
    ring
  have hdouble : ∀ t : ℕ, (lucasU prm (2 * t) : ℝ) = lucasU prm t * lucasV prm t ∧
      (lucasV prm (2 * t) : ℝ) = (lucasV prm t : ℝ) ^ 2 - 2 * (-1) ^ t := by
    intro t
    rw [hu, hu, hv, hv, pow_mul, pow_mul]
    constructor
    · field_simp
      ring
    · rw [show (-1 : ℝ) = α * β from hab.symm, mul_pow]
      ring
  have hv2 : ∀ t : ℕ, Even t → 4 ≤ (lucasV prm t : ℝ) ^ 2 := by
    intro t ht
    have h1 : α ^ t * β ^ t = 1 := by rw [← mul_pow, hab, ht.neg_one_pow]
    rw [hv]
    nlinarith [sq_nonneg (α ^ t - β ^ t)]
  have htele : ∀ t : ℕ, Even t → 0 < t →
      (lucasV prm (2 * t) : ℝ) / (lucasU prm (2 * t) : ℝ) ^ 2 =
        1 / (lucasU prm t : ℝ) ^ 2 - 2 / (lucasU prm (2 * t) : ℝ) ^ 2 := by
    intro t ht htp
    have h0 := hne0 (2 * t) (by omega)
    obtain ⟨d1, d2⟩ := hdouble t
    rw [d1] at h0 ⊢
    rw [d2, ht.neg_one_pow]
    have hu0 : (lucasU prm t : ℝ) ≠ 0 := left_ne_zero_of_mul h0
    have hv0 : (lucasV prm t : ℝ) ≠ 0 := right_ne_zero_of_mul h0
    field_simp
  have hpow : ∀ j : ℕ, k * 2 ^ (j + 1) = 2 * (k * 2 ^ j) := fun j => by ring
  have hpart : ∀ n : ℕ, 0 < n →
      ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j * (lucasV prm (k * 2 ^ j) : ℝ) /
            (lucasU prm (k * 2 ^ j) : ℝ) ^ 2 =
        ((-1 : ℝ) ^ k * 2 + (lucasV prm k : ℝ)) / (lucasU prm k : ℝ) ^ 2 +
          2 * (1 - (-1 : ℝ) ^ k) * (lucasV prm (2 * k) : ℝ) / (lucasU prm (2 * k) : ℝ) ^ 2 -
          (2 : ℝ) ^ (n + 1) / (lucasU prm (k * 2 ^ n) : ℝ) ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, Finset.sum_range_one, hpow 0]
      simp only [pow_zero, mul_one, one_mul, pow_one]
      have h0 := hne0 (2 * k) (by omega)
      obtain ⟨d1, d2⟩ := hdouble k
      rw [d1] at h0 ⊢
      rw [d2]
      have hu0 : (lucasU prm k : ℝ) ≠ 0 := left_ne_zero_of_mul h0
      have hv0 : (lucasV prm k : ℝ) ≠ 0 := right_ne_zero_of_mul h0
      rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> field_simp <;> ring
    | succ n hn ih =>
      have hev : Even (k * 2 ^ n) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact ⟨k * 2 ^ m, by ring⟩
      rw [Finset.sum_range_succ, ih, hpow n, mul_div_assoc ((2 : ℝ) ^ (n + 1)),
          htele _ hev (by positivity)]
      ring
  refine ⟨hpart, ?_⟩
  set f : ℕ → ℝ := fun j => (2 : ℝ) ^ j * (lucasV prm (k * 2 ^ j) : ℝ) /
      (lucasU prm (k * 2 ^ j) : ℝ) ^ 2 with hf
  set C : ℝ := ((-1 : ℝ) ^ k * 2 + (lucasV prm k : ℝ)) / (lucasU prm k : ℝ) ^ 2 +
      2 * (1 - (-1 : ℝ) ^ k) * (lucasV prm (2 * k) : ℝ) / (lucasU prm (2 * k) : ℝ) ^ 2 with hC
  have hbound : ∀ N : ℕ, (4 : ℝ) ^ N ≤ (lucasU prm (k * 2 ^ (N + 1)) : ℝ) ^ 2 := by
    intro N
    induction N with
    | zero =>
      have hz : lucasU prm (k * 2 ^ (0 + 1)) ≠ 0 := by
        have := hne0 (k * 2 ^ (0 + 1)) (by positivity)
        exact_mod_cast this
      have : (1 : ℤ) ≤ lucasU prm (k * 2 ^ (0 + 1)) ^ 2 := by
        nlinarith [Int.one_le_abs hz, sq_abs (lucasU prm (k * 2 ^ (0 + 1)))]
      rw [pow_zero]
      exact_mod_cast this
    | succ N ih =>
      rw [hpow (N + 1), (hdouble _).1, mul_pow, pow_succ]
      have := hv2 (k * 2 ^ (N + 1)) ⟨k * 2 ^ N, by ring⟩
      nlinarith [sq_nonneg (lucasU prm (k * 2 ^ (N + 1)) : ℝ)]
  have hg : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ (N + 1 + 1) /
      (lucasU prm (k * 2 ^ (N + 1)) : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun N => by positivity) (fun N => ?_)
    have hpos : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
    have hb := hbound N
    rw [div_le_iff₀ (lt_of_lt_of_le hpos hb)]
    calc (2 : ℝ) ^ (N + 1 + 1) = 4 * (1 / 2) ^ N * 4 ^ N := by
          have h1 : (1 / 2 : ℝ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
          rw [show (4 : ℝ) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num]
          linear_combination (-(4 * (2 : ℝ) ^ N)) * h1
      _ ≤ 4 * (1 / 2) ^ N * (lucasU prm (k * 2 ^ (N + 1)) : ℝ) ^ 2 := by gcongr
  have hnn : ∀ j : ℕ, 0 ≤ f (j + 1) := by
    intro j
    simp only [hf]
    rw [hpow j, hv, pow_mul α 2, pow_mul β 2]
    positivity
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,
    hasSum_iff_tendsto_nat_of_nonneg hnn, ← Filter.tendsto_add_atTop_iff_nat 1]
  have heq : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), f (i + 1) =
      C - f 0 - (2 : ℝ) ^ (N + 1 + 1) / (lucasU prm (k * 2 ^ (N + 1)) : ℝ) ^ 2 := by
    intro N
    have := hpart (N + 1) (by omega)
    rw [Finset.sum_range_succ'] at this
    simp only [hf, hC] at *
    linarith
  simp_rw [heq]
  simpa using (tendsto_const_nhds (x := C - f 0)).sub hg

/-- **An identity for products of two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$ satisfy $G_{j+2} = G_{j+1} + G_j$ and
$H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for all integers $k$, $r$ and $s$,
$$
5 G_k H_{k+s-r} - \left(G_{k+1} + G_{k-1}\right) \left(H_{k+s-r+1} + H_{k+s-r-1}\right)
= 2 (-1)^{k-r+1} \left(G_{r+1} + G_{r-1}\right) \left(H_{s+1} + H_{s-1}\right) +
2 (-1)^{k-r} \left(G_0 \left(H_{r+s} + H_{r+s-2}\right) +
G_1 \left(H_{r+s+1} + H_{r+s-1}\right)\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 19
(`jis-2024-24.6.2-prop-19`). -/
public theorem five_gibonacci_mul_sub_two_gibonacci
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r s : ℤ) :
    5 * G k * H (k + s - r) - (G (k + 1) + G (k - 1)) * (H (k + s - r + 1) + H (k + s - r - 1)) =
      (-1 : ℝ) ^ (k - r + 1) * 2 * (G (r + 1) + G (r - 1)) * (H (s + 1) + H (s - 1)) +
        (-1 : ℝ) ^ (k - r) * 2 *
          (G 0 * (H (r + s) + H (r + s - 2)) + G 1 * (H (r + s + 1) + H (r + s - 1))) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb]
  gold_split
  gold_atom k
  gold_atom r
  gold_atom s
  gold_finish

/-- **Seed expansion of a triple gibonacci product.** Let $G, H, I \colon \mathbb{Z} \to \mathbb{R}$
satisfy $G_{j+2} = G_{j+1} + G_j$, $H_{j+2} = H_{j+1} + H_j$ and $I_{j+2} = I_{j+1} + I_j$ for
every integer $j$. Then for all integers $k$, $r$, $s$,
$$G_0 H_0 I_{k+r+s-2} + (G_0 H_1 + G_1 H_0) I_{k+r+s-1} + G_1 H_1 I_{k+r+s}
= G_{s+1} H_{r+1} I_{k+1} + G_s H_r I_k - G_{s-1} H_{r-1} I_{k-1}.$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 27
(`jis-2024-24.6.2-prop-27`). -/
public theorem gibonacci_triple_product_seed_identity
    (G H I : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j) (k r s : ℤ) :
    G 0 * H 0 * I (k + r + s - 2) + (G 0 * H 1 + G 1 * H 0) * I (k + r + s - 1) +
        G 1 * H 1 * I (k + r + s) =
      G (s + 1) * H (r + 1) * I (k + 1) + G s * H r * I k - G (s - 1) * H (r - 1) * I (k - 1) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  obtain ⟨E, E', hIb⟩ := gib_binet I hI
  simp only [hGb, hHb, hIb]
  gold_split
  gold_atom k
  gold_atom r
  gold_atom s
  gold_finish

/-- **Lucas expansion of shifted gibonacci sums.** Let $F_m$ be the Fibonacci numbers, extended
to all integers $m$ by $F_{m+2} = F_{m+1} + F_m$, and let $L_m = F_{m-1} + F_{m+1}$ be the
Lucas numbers. Let $G : \mathbb{Z} \to \mathbb{R}$ be a gibonacci sequence, that is,
$G_{j+2} = G_{j+1} + G_j$ for every integer $j$. Then for all integers $k$ and $r$,
$G_{k+r+1} + G_{k+r-1} = L_k G_{r+1} + L_{k-1} G_r$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 28
(`jis-2024-24.6.2-prop-28`). -/
public theorem gibonacci_add_gibonacci_eq_lucas_combination
    (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1))
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (k r : ℤ) :
    G (k + r + 1) + G (k + r - 1) = L k * G (r + 1) + L (k - 1) * G r := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  simp only [hGb, hL]
  gold_split
  gold_atom k
  gold_atom r
  gold_finish

/-- **Seed form of a Lucas-type product identity for two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for all
integers $k$ and $r$,
$$
G_0 (H_{r+k} + H_{r+k-2}) + G_1 (H_{r+k+1} + H_{r+k-1}) =
G_r (H_k + H_{k-2}) + G_{r+1} (H_{k+1} + H_{k-1}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 29
(`jis-2024-24.6.2-prop-29`). -/
public theorem gibonacci_seed_lucas_like_identity
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r : ℤ) :
    G 0 * (H (r + k) + H (r + k - 2)) + G 1 * (H (r + k + 1) + H (r + k - 1)) =
      G r * (H k + H (k - 2)) + G (r + 1) * (H (k + 1) + H (k - 1)) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb]
  gold_split
  gold_atom k
  gold_atom r
  gold_finish

/-- **Hoggatt–Bicknell-type binomial sum with Fibonacci cubes.** Let $F_m$ denote the Fibonacci
numbers, extended to all integers $m$ by $F_{-m} = (-1)^{m+1} F_m$. If
$G : \mathbb{Z} \to \mathbb{R}$ satisfies $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, then
for every natural number $n$ and all integers $k$ and $r$,
$$
\sum_{j=0}^{4n+1} (-1)^{j+1} \binom{4n+1}{j} F_{j+k}^3 G_{j+r}
= 25^n \left(F_{2n+k+1}^3 G_{2n+r+1} - F_{2n+k}^3 G_{2n+r}\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 31
(`jis-2024-24.6.2-prop-31`). -/
public theorem alternating_binomial_sum_fib_cube_mul_gibonacci
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (n : ℕ) (k r : ℤ) :
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
        (Int.fib (j + k) : ℝ) ^ 3 * G (j + r) =
      (25 : ℝ) ^ n * ((Int.fib (2 * n + k + 1) : ℝ) ^ 3 * G (2 * n + r + 1) -
        (Int.fib (2 * n + k) : ℝ) ^ 3 * G (2 * n + r)) := by
  have hF : ∀ j : ℤ, (Int.fib (j + 2) : ℝ) = Int.fib (j + 1) + Int.fib j := by
    intro j; rw [Int.fib_add_two]; push_cast; ring
  have := alt_binom_four (fun m => (Int.fib m : ℝ)) (fun m => (Int.fib m : ℝ))
    (fun m => (Int.fib m : ℝ)) G hF hF hF hG n k k k r
  simp only [← pow_three, mul_assoc] at this ⊢
  exact this

/-- **Hoggatt–Bicknell-type binomial sum of four gibonacci sequences.** Let
$E, G, H, I : \mathbb{Z} \to \mathbb{R}$ satisfy $E_{j+2} = E_{j+1} + E_j$ for every integer $j$,
and likewise $G$, $H$ and $I$. Then for every natural number $n$ and all integers $k$, $r$, $s$
and $t$,
$$
\sum_{j=0}^{4n+1} (-1)^{j+1} \binom{4n+1}{j} E_{j+k} G_{j+r} H_{j+s} I_{j+t}
= 25^n \left(E_{2n+k+1} G_{2n+r+1} H_{2n+s+1} I_{2n+t+1} -
E_{2n+k} G_{2n+r} H_{2n+s} I_{2n+t}\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 32
(`jis-2024-24.6.2-prop-32`). -/
public theorem alternating_binomial_sum_four_gibonacci_product
    (E G H I : ℤ → ℝ) (hE : ∀ j : ℤ, E (j + 2) = E (j + 1) + E j)
    (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j) (n : ℕ) (k r s t : ℤ) :
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
        E (j + k) * G (j + r) * H (j + s) * I (j + t) =
      (25 : ℝ) ^ n *
        (E (2 * n + k + 1) * G (2 * n + r + 1) * H (2 * n + s + 1) * I (2 * n + t + 1) -
          E (2 * n + k) * G (2 * n + r) * H (2 * n + s) * I (2 * n + t)) := by
  exact alt_binom_four E G H I hE hG hH hI n k r s t

/-- **Mixed Melham-type sum for two gibonacci sequences.** Let $F_m$ be the Fibonacci numbers
($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$), and let $G, H \colon \mathbb{Z} \to \mathbb{R}$
satisfy $G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for
every natural number $n$ and all integers $k$, $r$,
$$6 \Bigl(\sum_{j=0}^{2n-1} G_{k+j}^2\Bigr) \Bigl(\sum_{j=0}^{2n-1} H_{r+j} G_{k+j}\Bigr)
= F_{2n}^2 \bigl(H_{r+n-2} G_{k+n-2}^3 + 4 H_{r+n-1} G_{k+n-1}^3 +
4 H_{r+n} G_{k+n}^3 + H_{r+n+1} G_{k+n+1}^3\bigr).$$

The paper leaves $n$ unquantified; it is taken as a natural number, as in
Proposition 8.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 33
(`jis-2024-24.6.2-prop-33`). -/
public theorem six_mul_sum_gibonacci_sq_mul_sum_mixed
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (n : ℕ) (k r : ℤ) :
    6 * (∑ j ∈ Finset.range (2 * n), G (k + j) ^ 2) *
        (∑ j ∈ Finset.range (2 * n), H (r + j) * G (k + j)) =
      (Nat.fib (2 * n) : ℝ) ^ 2 *
        (H (r + n - 2) * G (k + n - 2) ^ 3 + 4 * H (r + n - 1) * G (k + n - 1) ^ 3 +
          4 * H (r + n) * G (k + n) ^ 3 + H (r + n + 1) * G (k + n + 1) ^ 3) := by
  simp only [sq, sum_range_two_mul_gib_mul _ _ hG hG, sum_range_two_mul_gib_mul _ _ hH hG]
  rw [show k + n - 2 = k + n - 1 - 1 by ring, show r + n - 2 = r + n - 1 - 1 by ring]
  simp only [gib_succ G hG (k + n), gib_succ H hH (r + n)]
  rw [show k + n - 1 - 1 = k + n - 2 by ring, show r + n - 1 - 1 = r + n - 2 by ring,
    gib_pred G hG (k + n), gib_pred H hH (r + n)]
  ring

/-- **Four-sequence Melham-type identity for gibonacci sequences.** Let
$G, H, I, J : \mathbb{Z} \to \mathbb{R}$ satisfy $G_{j+2} = G_{j+1} + G_j$ for every integer $j$,
and likewise $H$, $I$ and $J$, and let $F_m$ denote the Fibonacci numbers. For every natural
number $n$ and all integers $k$, $r$, $s$ and $t$, writing
$S(X, x; Y, y) = \sum_{j=0}^{2n-1} X_{x+j} Y_{y+j}$ for sequences $X, Y$ and integers $x, y$,
$$
2 S(G, k; J, t) S(H, r; I, s) + 2 S(I, s; J, t) S(G, k; H, r) +
2 S(G, k; I, s) S(H, r; J, t)
= F_{2n}^2 \big(G_{k+n-2} H_{r+n-2} I_{s+n-2} J_{t+n-2} +
4 G_{k+n-1} H_{r+n-1} I_{s+n-1} J_{t+n-1} + 4 G_{k+n} H_{r+n} I_{s+n} J_{t+n} +
G_{k+n+1} H_{r+n+1} I_{s+n+1} J_{t+n+1}\big).
$$

The source leaves $n$ unquantified; it is taken to be a natural number.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 34
(`jis-2024-24.6.2-prop-34`). -/
public theorem four_gibonacci_melham_type_identity
    (G H I J : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hI : ∀ j : ℤ, I (j + 2) = I (j + 1) + I j)
    (hJ : ∀ j : ℤ, J (j + 2) = J (j + 1) + J j) (n : ℕ) (k r s t : ℤ) :
    2 * (∑ j ∈ Finset.range (2 * n), G (k + j) * J (t + j)) *
          (∑ j ∈ Finset.range (2 * n), H (r + j) * I (s + j)) +
        2 * (∑ j ∈ Finset.range (2 * n), I (s + j) * J (t + j)) *
          (∑ j ∈ Finset.range (2 * n), G (k + j) * H (r + j)) +
        2 * (∑ j ∈ Finset.range (2 * n), G (k + j) * I (s + j)) *
          (∑ j ∈ Finset.range (2 * n), H (r + j) * J (t + j)) =
      (Nat.fib (2 * n) : ℝ) ^ 2 *
        (G (k + n - 2) * H (r + n - 2) * I (s + n - 2) * J (t + n - 2) +
          4 * G (k + n - 1) * H (r + n - 1) * I (s + n - 1) * J (t + n - 1) +
          4 * G (k + n) * H (r + n) * I (s + n) * J (t + n) +
          G (k + n + 1) * H (r + n + 1) * I (s + n + 1) * J (t + n + 1)) := by
  simp only [sum_range_two_mul_gib_mul _ _ hG hJ, sum_range_two_mul_gib_mul _ _ hH hI,
    sum_range_two_mul_gib_mul _ _ hI hJ, sum_range_two_mul_gib_mul _ _ hG hH,
    sum_range_two_mul_gib_mul _ _ hG hI, sum_range_two_mul_gib_mul _ _ hH hJ]
  rw [show k + n - 2 = k + n - 1 - 1 by ring, show r + n - 2 = r + n - 1 - 1 by ring,
    show s + n - 2 = s + n - 1 - 1 by ring, show t + n - 2 = t + n - 1 - 1 by ring]
  simp only [gib_succ G hG (k + n), gib_succ H hH (r + n), gib_succ I hI (s + n),
    gib_succ J hJ (t + n)]
  rw [show k + n - 1 - 1 = k + n - 2 by ring, show r + n - 1 - 1 = r + n - 2 by ring,
    show s + n - 1 - 1 = s + n - 2 by ring, show t + n - 1 - 1 = t + n - 2 by ring,
    gib_pred G hG (k + n), gib_pred H hH (r + n), gib_pred I hI (s + n), gib_pred J hJ (t + n)]
  ring

/-- **Four-index product identity for two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $k$, $r$, $s$ and $t$,
$$
F_s (G_0 H_{k+r+t-1} + G_1 H_{k+r+t}) - (-1)^r F_{s-r} G_k (H_{t+1} + H_{t-1}) +
(-1)^r G_k H_{s-r+t} = G_{k+s} H_{r+t}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 36
(`jis-2024-24.6.2-prop-36`). -/
public theorem gibonacci_product_four_index_identity
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r s t : ℤ) :
    (Int.fib s : ℝ) * (G 0 * H (k + r + t - 1) + G 1 * H (k + r + t)) -
        (-1 : ℝ) ^ r * (Int.fib (s - r) : ℝ) * G k * (H (t + 1) + H (t - 1)) +
        (-1 : ℝ) ^ r * G k * H (s - r + t) =
      G (k + s) * H (r + t) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb]
  gold_split
  gold_atom k
  gold_atom r
  gold_atom s
  gold_atom t
  gold_finish

/-- **Two-sequence Candido-type identity for gibonacci sequences.** Let $G$ and $H$ be gibonacci
sequences, that is, functions $X : \mathbb{Z} \to \mathbb{R}$ with $X_{j+2} = X_{j+1} + X_j$
for every integer $j$. Then for all integers $r$ and $k$,

$$
2 (H_r G_k^3 + H_{r+1} G_{k+1}^3 + H_{r+2} G_{k+2}^3) =
(G_k^2 + G_{k+1}^2 + G_{k+2}^2)(H_r G_k + H_{r+1} G_{k+1} + H_{r+2} G_{k+2}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 37
(`jis-2024-24.6.2-prop-37`). -/
public theorem gibonacci_candido_two_sequence
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (r k : ℤ) :
    2 * (H r * G k ^ 3 + H (r + 1) * G (k + 1) ^ 3 + H (r + 2) * G (k + 2) ^ 3) =
      (G k ^ 2 + G (k + 1) ^ 2 + G (k + 2) ^ 2) *
        (H r * G k + H (r + 1) * G (k + 1) + H (r + 2) * G (k + 2)) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb]
  gold_split
  gold_atom k
  gold_atom r
  gold_finish

/-- **Four-sequence Candido-type identity for gibonacci sequences.** Let $G$, $H$, $M$, $N$ be
gibonacci sequences, that is, functions $X : \mathbb{Z} \to \mathbb{R}$ with
$X_{j+2} = X_{j+1} + X_j$ for every integer $j$. For two such sequences $X$, $Y$ and integers
$x$, $y$ write $T(X, x; Y, y) = X_x Y_y + X_{x+1} Y_{y+1} + X_{x+2} Y_{y+2}$. Then for all
integers $k$, $r$, $s$, $t$,

$$
6 (G_k H_r M_s N_t + G_{k+1} H_{r+1} M_{s+1} N_{t+1} + G_{k+2} H_{r+2} M_{s+2} N_{t+2}) =
T(G, k; M, s) \, T(H, r; N, t) + T(G, k; H, r) \, T(M, s; N, t) +
T(G, k; N, t) \, T(H, r; M, s).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 38
(`jis-2024-24.6.2-prop-38`). -/
public theorem gibonacci_candido_four_sequence
    (G H M N : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (hM : ∀ j : ℤ, M (j + 2) = M (j + 1) + M j)
    (hN : ∀ j : ℤ, N (j + 2) = N (j + 1) + N j) (k r s t : ℤ) :
    6 * (G k * H r * M s * N t + G (k + 1) * H (r + 1) * M (s + 1) * N (t + 1) +
        G (k + 2) * H (r + 2) * M (s + 2) * N (t + 2)) =
      (G k * M s + G (k + 1) * M (s + 1) + G (k + 2) * M (s + 2)) *
          (H r * N t + H (r + 1) * N (t + 1) + H (r + 2) * N (t + 2)) +
        (G k * H r + G (k + 1) * H (r + 1) + G (k + 2) * H (r + 2)) *
          (M s * N t + M (s + 1) * N (t + 1) + M (s + 2) * N (t + 2)) +
        (G k * N t + G (k + 1) * N (t + 1) + G (k + 2) * N (t + 2)) *
          (H r * M s + H (r + 1) * M (s + 1) + H (r + 2) * M (s + 2)) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  obtain ⟨E, E', hMb⟩ := gib_binet M hM
  obtain ⟨P, P', hNb⟩ := gib_binet N hN
  simp only [hGb, hHb, hMb, hNb]
  gold_split
  gold_atom k
  gold_atom r
  gold_atom s
  gold_atom t
  gold_finish

/-- **Two-sequence Gelin–Cesàro derivative identity for gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and put
$e_G = G_0^2 - G_1^2 + G_0 G_1$. Then for all integers $k$ and $r$,
$$
H_{k+r-2} G_{k-1} G_{k+1} G_{k+2} + G_{k-2} H_{k+r-1} G_{k+1} G_{k+2} +
G_{k-2} G_{k-1} H_{k+r+1} G_{k+2} + G_{k-2} G_{k-1} G_{k+1} H_{k+r+2} =
4 H_{k+r} G_k^3 - 2 e_G G_0 (H_{r+2} + H_r) + 2 e_G G_1 (H_{r+1} + H_{r-1}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 42
(`jis-2024-24.6.2-prop-42`). -/
public theorem gibonacci_gelin_cesaro_two_sequence
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r : ℤ) :
    H (k + r - 2) * G (k - 1) * G (k + 1) * G (k + 2) +
        G (k - 2) * H (k + r - 1) * G (k + 1) * G (k + 2) +
        G (k - 2) * G (k - 1) * H (k + r + 1) * G (k + 2) +
        G (k - 2) * G (k - 1) * G (k + 1) * H (k + r + 2) =
      4 * H (k + r) * G k ^ 3 -
        2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 0 * (H (r + 2) + H r) +
        2 * (G 0 ^ 2 - G 1 ^ 2 + G 0 * G 1) * G 1 * (H (r + 1) + H (r - 1)) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb]
  gold_split
  gold_atom_sign k e he
  gold_atom r
  gold_finish_sign he

/-- **Lucas-weighted identity for two gibonacci sequences.** Let $F_m$ be the Fibonacci numbers
extended to all integers $m$ ($F_0 = 0$, $F_1 = 1$, $F_{m+2} = F_{m+1} + F_m$) and
$L_m = F_{m-1} + F_{m+1}$ the Lucas numbers, and let $G, H \colon \mathbb{Z} \to \mathbb{R}$
satisfy $G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for
all integers $r$, $s$, $t$,
$$L_r (G_0 H_{s+t-1} + G_1 H_{s+t}) - (-1)^r G_{s-r} (H_{t+1} + H_{t-1})
= H_{r+t} (G_{s+1} + G_{s-1}).$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 44
(`jis-2024-24.6.2-prop-44`). -/
public theorem lucas_mul_gibonacci_seed_sub_eq
    (L : ℤ → ℝ) (hL : ∀ m : ℤ, L m = Int.fib (m - 1) + Int.fib (m + 1))
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (r s t : ℤ) :
    L r * (G 0 * H (s + t - 1) + G 1 * H (s + t)) -
        (-1 : ℝ) ^ r * G (s - r) * (H (t + 1) + H (t - 1)) =
      H (r + t) * (G (s + 1) + G (s - 1)) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb, hL]
  gold_split
  gold_atom r
  gold_atom s
  gold_atom t
  gold_finish

/-- **Two-sequence Catalan-type identity for gibonacci sequences.** Let $F_m$ be the Fibonacci
numbers, extended to all integers $m$ by $F_{m+2} = F_{m+1} + F_m$, and let $G$ and $H$ be
gibonacci sequences, that is, functions $X : \mathbb{Z} \to \mathbb{R}$ with
$X_{j+2} = X_{j+1} + X_j$ for every integer $j$. Then for all integers $k$, $r$, $s$, $t$,

$$
G_{k+s-r} H_{k+r+t} + G_{k+s+r} H_{k-r+t} =
2 G_{k+s} H_{k+t} +
(-1)^{k+r} F_r^2 \bigl(G_0 (H_{s+t} + H_{s+t-2}) + G_1 (H_{s+t+1} + H_{s+t-1})\bigr) -
(-1)^{k+r} F_r^2 (G_{s+1} + G_{s-1}) (H_{t+1} + H_{t-1}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 45
(`jis-2024-24.6.2-prop-45`). -/
public theorem gibonacci_catalan_type_two_sequence
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r s t : ℤ) :
    G (k + s - r) * H (k + r + t) + G (k + s + r) * H (k - r + t) =
      2 * G (k + s) * H (k + t) +
        (-1 : ℝ) ^ (k + r) * (Int.fib r : ℝ) ^ 2 *
          (G 0 * (H (s + t) + H (s + t - 2)) + G 1 * (H (s + t + 1) + H (s + t - 1))) -
        (-1 : ℝ) ^ (k + r) * (Int.fib r : ℝ) ^ 2 *
          (G (s + 1) + G (s - 1)) * (H (t + 1) + H (t - 1)) := by
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  obtain ⟨C, D, hHb⟩ := gib_binet H hH
  simp only [hGb, hHb]
  gold_split
  gold_atom_sign k e he
  gold_atom_sign r e' he'
  gold_atom s
  gold_atom t
  gold_finish_sign2 he he'

set_option maxRecDepth 20000 in
/-- **Gibonacci identity with Fibonacci-square denominators.** Let $G : \mathbb{Z} \to \mathbb{R}$,
written $j \mapsto G_j$, satisfy $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $r$ and $k$,
$$
\frac{G_{r+2}}{F_{2k}^2 + 1} - \frac{G_r}{F_{2k+2}^2 + 1} =
\frac{G_{2k+r+3} + G_{2k+r+1}}{F_{2k+1} (F_{2k+1}^2 + 1)} - \frac{G_{r+1}}{F_{2k+1}^2 + 1}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 46
(`jis-2024-24.6.2-prop-46`). -/
public theorem gibonacci_div_fib_sq_add_one_identity
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (r k : ℤ) :
    G (r + 2) / ((Int.fib (2 * k) : ℝ) ^ 2 + 1) - G r / ((Int.fib (2 * k + 2) : ℝ) ^ 2 + 1) =
      (G (2 * k + r + 3) + G (2 * k + r + 1)) /
          ((Int.fib (2 * k + 1) : ℝ) * ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1)) -
        G (r + 1) / ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1) := by
  have d1 : (Int.fib (2 * k) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have d2 : (Int.fib (2 * k + 2) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have d3 : (Int.fib (2 * k + 1) : ℝ) ≠ 0 := by exact_mod_cast Int.fib_two_mul_add_one_pos.ne'
  have d4 : (Int.fib (2 * k + 1) : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [div_sub_div _ _ d1 d2, div_sub_div _ _ (mul_ne_zero d3 d4) d4, div_eq_div_iff
    (mul_ne_zero d1 d2) (mul_ne_zero (mul_ne_zero d3 d4) d4)]
  obtain ⟨A, B, hGb⟩ := gib_binet G hG
  rw [show 2 * k = k + k by ring]
  simp only [hGb]
  gold_split
  gold_atom_sign k e he
  gold_atom r
  gold_finish_sign he

/-- **Ratio form of the Binet formula for Horadam sequences.** Let $P$, $Q$, $\sigma$, $\tau$ be
real numbers with $Q \neq 0$, $\sigma + \tau = P$ and $\sigma \tau = Q$, and let
$W \colon \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = P W_{j+1} - Q W_j$ for every integer $j$.
Then for every integer $k$: if $W_1 \neq \sigma W_0$, then
$$\frac{W_{k+1} - \sigma W_k}{W_1 - \sigma W_0} = \tau^k,$$
and if $W_1 \neq \tau W_0$, then
$$\frac{W_{k+1} - \tau W_k}{W_1 - \tau W_0} = \sigma^k.$$

This covers the paper's sequence $W_j(W_0, W_1; p)$, the case $P = p$, $Q = -1$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Lemma 47
(`jis-2024-24.6.2-lem-47`). -/
public theorem horadam_sub_root_mul_div_eq_zpow
    (W : ℤ → ℝ) (P Q σ τ : ℝ) (hQ : Q ≠ 0)
    (hW : ∀ j : ℤ, W (j + 2) = P * W (j + 1) - Q * W j)
    (hsum : σ + τ = P) (hprod : σ * τ = Q) (k : ℤ) :
    (W 1 - σ * W 0 ≠ 0 → (W (k + 1) - σ * W k) / (W 1 - σ * W 0) = τ ^ k) ∧
      (W 1 - τ * W 0 ≠ 0 → (W (k + 1) - τ * W k) / (W 1 - τ * W 0) = σ ^ k) := by
  have hσ0 : σ ≠ 0 := fun h => hQ (by rw [← hprod, h, zero_mul])
  have hτ0 : τ ≠ 0 := fun h => hQ (by rw [← hprod, h, mul_zero])
  have key : ∀ (a b : ℝ), b ≠ 0 → a + b = P → a * b = Q →
      ∀ k : ℤ, W (k + 1) - a * W k = b ^ k * (W 1 - a * W 0) := by
    intro a b hb hs hp k
    refine horadam_ext (P := P) hQ (fun k => W (k + 1) - a * W k)
      (fun k => b ^ k * (W 1 - a * W 0)) (fun j => ?_) (fun j => ?_) ?_ ?_ k
    · have e1 := hW (j + 1)
      have e2 := hW j
      ring_nf at e1 e2 ⊢
      linear_combination e1 - a * e2
    · simp only [zpow_add₀ hb, zpow_ofNat]
      rw [← hs, ← hp]; ring
    · simp
    · have := hW 0
      norm_num at this ⊢
      rw [this, ← hs, ← hp]; ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [key σ τ hτ0 hsum hprod k, mul_div_assoc, div_self h, mul_one]
  · rw [key τ σ hσ0 (by rw [add_comm, hsum]) (by rw [mul_comm, hprod]) k, mul_div_assoc,
      div_self h, mul_one]

/-- **Product exchange identity for two Horadam sequences.** Let $P$, $Q$ be real numbers with
$Q \neq 0$, and let $W, Z \colon \mathbb{Z} \to \mathbb{R}$ satisfy
$W_{j+2} = P W_{j+1} - Q W_j$ and $Z_{j+2} = P Z_{j+1} - Q Z_j$ for every integer $j$. Then for
all integers $r$, $k$,
$$Z_r W_{k+1} - Q Z_{r-1} W_k = W_1 Z_{k+r} - Q W_0 Z_{k+r-1}.$$

The paper states this for $Q < 0$; the identity holds for every $Q \neq 0$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 48
(`jis-2024-24.6.2-prop-48`). -/
public theorem horadam_product_exchange_identity
    (W Z : ℤ → ℝ) (P Q : ℝ) (hQ : Q ≠ 0)
    (hW : ∀ j : ℤ, W (j + 2) = P * W (j + 1) - Q * W j)
    (hZ : ∀ j : ℤ, Z (j + 2) = P * Z (j + 1) - Q * Z j) (r k : ℤ) :
    Z r * W (k + 1) - Q * Z (r - 1) * W k = W 1 * Z (k + r) - Q * W 0 * Z (k + r - 1) := by
  refine horadam_ext (P := P) hQ (fun k => Z r * W (k + 1) - Q * Z (r - 1) * W k)
    (fun k => W 1 * Z (k + r) - Q * W 0 * Z (k + r - 1)) (fun j => ?_) (fun j => ?_) ?_ ?_ k
  · have e1 := hW (j + 1)
    have e2 := hW j
    generalize Z r = z0
    generalize Z (r - 1) = z1
    ring_nf at e1 e2 ⊢
    linear_combination z0 * e1 - Q * z1 * e2
  · have e1 := hZ (j + r)
    have e2 := hZ (j + r - 1)
    ring_nf at e1 e2 ⊢
    linear_combination W 1 * e1 - Q * W 0 * e2
  · simp only [zero_add]
    ring
  · have e1 := hW 0
    have e2 := hZ (r - 1)
    rw [show r - 1 + 2 = 1 + r by ring, show r - 1 + 1 = r by ring] at e2
    rw [show (0 : ℤ) + 2 = 1 + 1 by norm_num, zero_add] at e1
    rw [e1, e2]
    ring_nf

/-- **Companion Lucas sequence identity for Horadam sequences.** Let $P$, $Q$ be real numbers
with $Q \neq 0$. Let $W \colon \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = P W_{j+1} - Q W_j$
for every integer $j$, and let $V \colon \mathbb{Z} \to \mathbb{R}$ (the companion Lucas sequence)
satisfy the same recurrence with $V_0 = 2$ and $V_1 = P$. Then for all integers $k$, $r$,
$$V_r W_{k+1} - Q V_{r-1} W_k = W_{k+r+1} - Q W_{k+r-1}.$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 49
(`jis-2024-24.6.2-prop-49`). -/
public theorem horadam_companion_lucas_mul_identity
    (V W : ℤ → ℝ) (P Q : ℝ) (hQ : Q ≠ 0)
    (hV : ∀ j : ℤ, V (j + 2) = P * V (j + 1) - Q * V j) (hV0 : V 0 = 2) (hV1 : V 1 = P)
    (hW : ∀ j : ℤ, W (j + 2) = P * W (j + 1) - Q * W j) (k r : ℤ) :
    V r * W (k + 1) - Q * V (r - 1) * W k = W (k + r + 1) - Q * W (k + r - 1) := by
  have base : ∀ r : ℤ, V r * W 1 - Q * V (r - 1) * W 0 = W (r + 1) - Q * W (r - 1) := by
    intro r
    refine horadam_ext (P := P) hQ (fun r => V r * W 1 - Q * V (r - 1) * W 0)
      (fun r => W (r + 1) - Q * W (r - 1)) (fun j => ?_) (fun j => ?_) ?_ ?_ r
    · have e1 := hV j
      have e2 := hV (j - 1)
      ring_nf at e1 e2 ⊢
      linear_combination W 1 * e1 - Q * W 0 * e2
    · have e1 := hW (j + 1)
      have e2 := hW (j - 1)
      ring_nf at e1 e2 ⊢
      linear_combination e1 - Q * e2
    · have hv := hV (-1)
      have hw := hW (-1)
      norm_num at hv hw ⊢
      rw [hV0, hV1] at hv
      rw [hV0]
      linear_combination (-W 0) * hv + hw
    · have hw := hW 0
      norm_num at hw ⊢
      rw [hV0, hV1, hw]; ring
  refine horadam_ext (P := P) hQ (fun k => V r * W (k + 1) - Q * V (r - 1) * W k)
    (fun k => W (k + r + 1) - Q * W (k + r - 1)) (fun j => ?_) (fun j => ?_) ?_ ?_ k
  · have e1 := hW (j + 1)
    have e2 := hW j
    generalize V r = v0
    generalize V (r - 1) = v1
    ring_nf at e1 e2 ⊢
    linear_combination v0 * e1 - Q * v1 * e2
  · have e1 := hW (j + r + 1)
    have e2 := hW (j + r - 1)
    ring_nf at e1 e2 ⊢
    linear_combination e1 - Q * e2
  · simpa [add_comm] using base r
  · have hw := hW 0
    have h2 := base (r + 1)
    have hv := hV (r - 1)
    rw [show r - 1 + 2 = r + 1 by ring, show r - 1 + 1 = r by ring] at hv
    norm_num at hw
    rw [show r + 1 - 1 = r by ring, hv] at h2
    simp only [show (1 : ℤ) + 1 = 2 by norm_num, show 1 + r + 1 = r + 1 + 1 by ring,
      show 1 + r - 1 = r by ring, hw]
    linear_combination h2

/-- **Companion Binet formula for generalized Fibonacci sequences.** Let $p$ be a real number and
let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$ for every integer $j$. Put
$\sigma = (p + \sqrt{p^2 + 4})/2$ and $\tau = (p - \sqrt{p^2 + 4})/2$. Then for every integer
$j$,
$$
(W_1 - W_0 \tau) \sigma^j + (W_1 - W_0 \sigma) \tau^j = W_{j+1} + W_{j-1}.
$$

Here $A = W_1 - W_0 \tau$ and $B = W_1 - W_0 \sigma$ are the Binet constants of $W$, so that
$W_j = (A \sigma^j - B \tau^j)/(\sigma - \tau)$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Lemma 13
(`jis-2024-24.6.2-lem-13`). -/
public theorem generalizedFibonacci_binet_add_eq_add
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) (j : ℤ) :
    (W 1 - W 0 * τ) * σ ^ j + (W 1 - W 0 * σ) * τ ^ j = W (j + 1) + W (j - 1) := by
  have hδ : √(p ^ 2 + 4) ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hδ0 : 0 < √(p ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hσsq : σ ^ 2 = p * σ + 1 := by rw [hσ]; linear_combination hδ / 4
  have hτsq : τ ^ 2 = p * τ + 1 := by rw [hτ]; linear_combination hδ / 4
  have hσ0 : σ ≠ 0 := by
    intro h; rw [h] at hσsq; norm_num at hσsq
  have hτ0 : τ ≠ 0 := by
    intro h; rw [h] at hτsq; norm_num at hτsq
  have hsum : σ + τ = p := by rw [hσ, hτ]; ring
  have hprod : σ * τ = -1 := by rw [hσ, hτ]; linear_combination -hδ / 4
  refine horadam_ext (P := p) (Q := -1) (by norm_num)
    (fun j => (W 1 - W 0 * τ) * σ ^ j + (W 1 - W 0 * σ) * τ ^ j)
    (fun j => W (j + 1) + W (j - 1)) (fun j => ?_) (fun j => ?_) ?_ ?_ j
  · simp only [zpow_add₀ hσ0, zpow_add₀ hτ0, zpow_ofNat, hσsq, hτsq]
    ring
  · have e1 := hW (j + 1)
    have e2 := hW (j - 1)
    ring_nf at e1 e2 ⊢
    linear_combination e1 + e2
  · have e := hW (-1)
    norm_num at e ⊢
    linear_combination (-W 0) * hsum + e
  · have e := hW 0
    norm_num at e ⊢
    rw [e]
    linear_combination W 1 * hsum - 2 * W 0 * hprod

/-- **Real part of the derivative of the generalized Fibonacci function at integers.** Let $p$
be a real number and let $W : \mathbb{Z} \to \mathbb{R}$ satisfy $W_{j+2} = p W_{j+1} + W_j$ for
every integer $j$. Put $\delta = \sqrt{p^2 + 4}$, $\sigma = (p + \delta)/2$,
$\tau = (p - \delta)/2$, $A = W_1 - W_0 \tau$ and $B = W_1 - W_0 \sigma$. For an integer $m$,
define $w : \mathbb{R} \to \mathbb{C}$ by

$$
w(x) = \frac{A \sigma^x - B (-\tau)^x e^{i \pi (2m + 1) x}}{\delta}.
$$

Then for every integer $j$, $\operatorname{Re} w'(j) = (W_{j+1} + W_{j-1}) \ln \sigma / \delta$.

Since $\tau < 0$, $w(x)$ is $(A \sigma^x - B \tau^x)/\delta$ with $\tau^x$ read on the branch
$(-\tau)^x e^{i \pi (2m + 1) x}$; this is the generalized Fibonacci function of the journal text.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Theorem 15
(`jis-2024-24.6.2-thm-15`). -/
public theorem generalizedFibonacci_function_deriv_re
    (W : ℤ → ℝ) (p : ℝ) (hW : ∀ j : ℤ, W (j + 2) = p * W (j + 1) + W j) (σ τ : ℝ)
    (hσ : σ = (p + √(p ^ 2 + 4)) / 2) (hτ : τ = (p - √(p ^ 2 + 4)) / 2) (m j : ℤ) :
    (deriv (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I)) / (√(p ^ 2 + 4) : ℝ))
      (j : ℝ)).re =
      (W (j + 1) + W (j - 1)) / √(p ^ 2 + 4) * Real.log σ := by
  have hδ2 : √(p ^ 2 + 4) ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hδpos : 0 < √(p ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  have hδp : |p| < √(p ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hσpos : 0 < σ := by
    rw [hσ]; have := neg_abs_le p; linarith
  have hτneg : τ < 0 := by
    rw [hτ]; have := le_abs_self p; linarith
  have hστ : σ * (-τ) = 1 := by rw [hσ, hτ]; linear_combination hδ2 / 4
  have hlog : Real.log (-τ) = -Real.log σ := by
    have : -τ = σ⁻¹ := eq_inv_of_mul_eq_one_right hστ
    rw [this, Real.log_inv]
  have hbinet := generalizedFibonacci_binet_add_eq_add W p hW σ τ hσ hτ j
  set a := W 1 - W 0 * τ
  set b := W 1 - W 0 * σ
  set δ := √(p ^ 2 + 4)
  have h1 := ((Real.hasStrictDerivAt_const_rpow hσpos (j : ℝ)).hasDerivAt.const_mul a).ofReal_comp
  have h2 := (hasDerivAt_neg_rpow_branch τ hτneg m (j : ℝ)).const_mul (b : ℂ)
  have hd := (h1.sub h2).div_const (δ : ℂ)
  have hd' : HasDerivAt (fun x : ℝ => ((((W 1 - W 0 * τ) * σ ^ x : ℝ) : ℂ) -
        ((W 1 - W 0 * σ : ℝ) : ℂ) * (((-τ) ^ x : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * x * Complex.I)) / (√(p ^ 2 + 4) : ℝ))
      ((((a * (σ ^ (j : ℝ) * Real.log σ) : ℝ) : ℂ) -
        (b : ℂ) * ((((-τ) ^ (j : ℝ) : ℝ) : ℂ) *
          Complex.exp (Real.pi * (2 * m + 1) * ((j : ℤ) : ℝ) * Complex.I) *
            (Real.pi * (2 * m + 1) * Complex.I + Real.log (-τ)))) / (δ : ℂ)) (j : ℝ) := by
    convert hd using 1
    funext x
    simp only [Pi.sub_apply, a, b, δ]
    ring
  rw [hd'.deriv]
  have hexp : Complex.exp (Real.pi * (2 * m + 1) * ((j : ℤ) : ℝ) * Complex.I) =
      (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * (2 * m + 1) * (((j : ℤ) : ℝ) : ℂ) * Complex.I =
        (((2 * m + 1) * j : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_mul]
    have : (-1 : ℂ) ^ (2 * m + 1) = -1 := Odd.neg_one_zpow ⟨m, rfl⟩
    rw [this]; push_cast; rfl
  rw [hexp, Real.rpow_intCast, Real.rpow_intCast]
  simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, sub_zero, Complex.re_ofNat, Complex.intCast_re, Complex.im_ofNat,
    Complex.intCast_im, Complex.one_re, zero_mul, add_zero, Complex.one_im, mul_one, sub_self,
    log_neg_eq_log, zero_add]
  rw [Real.log_neg_eq_log] at hlog
  rw [hlog, ← hbinet, ← mul_zpow, show -τ * -1 = τ by ring]
  field_simp
  ring

end

end MetaMathlibExt
