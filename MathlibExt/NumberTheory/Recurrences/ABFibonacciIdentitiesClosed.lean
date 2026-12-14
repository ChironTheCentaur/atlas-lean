/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.ArithmeticFunction.UnitaryConvolution
public import MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Identities for (a, b)-Fibonacci, Lucas, and Horadam sequences

We prove the remaining theorems from Emil Daniel Schwab, "Fibonacci Numbers via Dirichlet
Convolution and Lucas Numbers via Unitary Convolution", *Journal of Integer Sequences* 28 (2025),
Article 25.1.7: weighted Lucas sums (Theorem 5), Fibonacci alternating sums (Theorem 10(b)),
shifted k-Lucas sums (Corollary 9), Horadam scaling (Lemma 6), Dirichlet and unitary convolution
identities (Theorem 3), mixed Lucas–Fibonacci convolutions (Theorem 13), and Szakács's
self-convolution identity (Theorem 15).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted

open MetaMathlibExt (powOmega unitaryConv multiplicativeOfPrimePowers)

private theorem lucasAB_succ_eq_fibAB_add (a b : ℂ) (k : ℕ) :
    lucasAB a b (k + 1) = fibAB a b (k + 2) + b * fibAB a b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [fibAB, lucasAB]
  | one => simp [fibAB, lucasAB]; ring
  | more k ih₀ ih₁ =>
    rw [lucasAB_add_two a b (k + 1), ih₁, ih₀, fibAB_add_two a b (k + 2), fibAB_add_two a b k]
    ring

private theorem fibAB_succ_mul_disc (a b : ℂ) (k : ℕ) :
    (a ^ 2 + 4 * b) * fibAB a b (k + 1) = lucasAB a b (k + 2) + b * lucasAB a b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [fibAB, lucasAB]; ring
  | one => simp [fibAB, lucasAB]; ring
  | more k ih₀ ih₁ =>
    calc
      (a ^ 2 + 4 * b) * fibAB a b (k + 3) =
          a * ((a ^ 2 + 4 * b) * fibAB a b (k + 2)) +
            b * ((a ^ 2 + 4 * b) * fibAB a b (k + 1)) := by
        rw [fibAB_add_two a b (k + 1)]
        ring
      _ = lucasAB a b (k + 4) + b * lucasAB a b (k + 2) := by
        rw [ih₁, ih₀, lucasAB_add_two a b (k + 2), lucasAB_add_two a b k]
        ring

private theorem fibAB_add_succ (a b : ℂ) (p q : ℕ) :
    fibAB a b (p + q + 1) =
      fibAB a b (p + 1) * fibAB a b (q + 1) + b * fibAB a b p * fibAB a b q := by
  induction p using Nat.twoStepInduction with
  | zero => simp [fibAB]
  | one =>
    rw [show 1 + q + 1 = q + 2 by omega, fibAB_add_two]
    simp [fibAB]
  | more p ih₀ ih₁ =>
    have h1 : p + 2 + q + 1 = (p + q + 1) + 2 := by omega
    have h2 : p + 1 + q + 1 = (p + q + 1) + 1 := by omega
    rw [h1, fibAB_add_two, ← h2, ih₁, ih₀, fibAB_add_two a b (p + 1), fibAB_add_two a b p]
    ring

private theorem fibAB_cassini (a b : ℂ) (k : ℕ) :
    fibAB a b (k + 2) * fibAB a b k - fibAB a b (k + 1) ^ 2 = -(-b) ^ k := by
  induction k with
  | zero => simp [fibAB]
  | succ k ih =>
    rw [fibAB_add_two a b (k + 1), pow_succ (-b) k]
    have hstep := fibAB_add_two a b k
    calc
      (a * fibAB a b (k + 2) + b * fibAB a b (k + 1)) * fibAB a b (k + 1) -
          fibAB a b (k + 2) ^ 2 =
        b * fibAB a b (k + 1) ^ 2 -
          fibAB a b (k + 2) * (fibAB a b (k + 2) - a * fibAB a b (k + 1)) := by ring
      _ = b * fibAB a b (k + 1) ^ 2 - fibAB a b (k + 2) * (b * fibAB a b k) := by
        rw [hstep]; ring
      _ = -b * (fibAB a b (k + 2) * fibAB a b k - fibAB a b (k + 1) ^ 2) := by ring
      _ = -((-b) ^ k * -b) := by rw [ih]; ring

private theorem fibAB_two_mul (a b : ℂ) (k : ℕ) :
    fibAB a b (2 * k) = fibAB a b k * lucasAB a b k := by
  cases k with
  | zero => simp
  | succ k =>
    have h := fibAB_add_succ a b k (k + 1)
    rw [show k + (k + 1) + 1 = 2 * (k + 1) by omega] at h
    rw [h, lucasAB_succ_eq_fibAB_add]
    ring

private theorem fibAB_two_mul_add_one (a b : ℂ) (k : ℕ) :
    fibAB a b (2 * k + 1) = fibAB a b (k + 1) * lucasAB a b k - (-b) ^ k := by
  cases k with
  | zero => simp [fibAB, lucasAB]; ring
  | succ k =>
    have h := fibAB_add_succ a b (k + 1) (k + 1)
    rw [show k + 1 + (k + 1) + 1 = 2 * (k + 1) + 1 by omega] at h
    have hc := fibAB_cassini a b k
    rw [h, lucasAB_succ_eq_fibAB_add, pow_succ (-b) k]
    calc
      fibAB a b (k + 2) * fibAB a b (k + 2) + b * fibAB a b (k + 1) * fibAB a b (k + 1) =
        fibAB a b (k + 2) * (fibAB a b (k + 2) + b * fibAB a b k) -
          b * (fibAB a b (k + 2) * fibAB a b k - fibAB a b (k + 1) ^ 2) := by ring
      _ = fibAB a b (k + 2) * (fibAB a b (k + 2) + b * fibAB a b k) - (-b) ^ k * -b := by
        rw [hc]; ring

private theorem lucasAB_eq_add_pow (a b α β : ℂ) (hsum : α + β = a) (hprod : α * β = -b)
    (m : ℕ) : lucasAB a b m = α ^ m + β ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasAB]; ring
  | one => simp [lucasAB, hsum]
  | more m ih₀ ih₁ =>
    rw [lucasAB_add_two, ih₁, ih₀, ← hsum, show b = -(α * β) by linear_combination hprod,
      pow_succ α (m + 1), pow_succ β (m + 1), pow_succ α m, pow_succ β m]
    ring

private theorem fibAB_succ_eq_sum_pow (a b α β : ℂ) (hsum : α + β = a) (hprod : α * β = -b)
    (m : ℕ) :
    fibAB a b (m + 1) = ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [fibAB]
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [fibAB, hsum, add_comm]
  | more m ih₀ ih₁ =>
    rw [fibAB_add_two a b (m + 1), ih₁, ih₀, ← hsum,
      show b = -(α * β) by linear_combination hprod]
    have h1 : α * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
        ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 2 - (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 2 - (j + 1) = m + 1 - j by omega, pow_succ']
      ring
    have h2 : β * ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) =
        β ^ (m + 2) +
          ∑ j ∈ Finset.range (m + 1), α ^ (j + 1) * β ^ (m + 2 - (j + 1)) := by
      rw [Finset.mul_sum, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, ← pow_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      have hexp : m + 1 - (j + 1) + 1 = m + 2 - (j + 1) := by omega
      rw [mul_left_comm, ← pow_succ', hexp]
    have h3 : (α * β) * ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) =
        ∑ j ∈ Finset.range (m + 1), α ^ (j + 1) * β ^ (m + 2 - (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < m + 1 := Finset.mem_range.mp hj
      have hexp : m - j + 1 = m + 2 - (j + 1) := by omega
      calc
        α * β * (α ^ j * β ^ (m - j)) = (α * α ^ j) * (β ^ (m - j) * β) := by ring
        _ = α ^ (j + 1) * β ^ (m + 2 - (j + 1)) := by rw [← pow_succ', ← pow_succ, hexp]
    have hrhs : ∑ j ∈ Finset.range (m + 3), α ^ j * β ^ (m + 2 - j) =
        β ^ (m + 2) + ∑ j ∈ Finset.range (m + 2), α ^ (j + 1) * β ^ (m + 2 - (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hrhs]
    linear_combination h1 + h2 - h3

private theorem dirichlet_mul_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime)
    (m : ℕ) :
    (f * g) (p ^ m) = ∑ j ∈ Finset.range (m + 1), f (p ^ j) * g (p ^ (m - j)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hj' hp.pos]

private theorem sum_pow_mul_fibAB_all (c d z : ℂ) (hz : z ^ 2 - c * z - d ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, z ^ (n - i) * fibAB c d i =
      (z ^ (n + 1) - z * fibAB c d (n + 1) - d * fibAB c d n) / (z ^ 2 - c * z - d) := by
  apply (eq_div_iff hz).2
  induction n with
  | zero => simp [fibAB]
  | succ n ih =>
    have hsum : ∑ i ∈ Finset.Icc 1 (n + 1), z ^ (n + 1 - i) * fibAB c d i =
        z * (∑ i ∈ Finset.Icc 1 n, z ^ (n - i) * fibAB c d i) + fibAB c d (n + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Finset.mem_Icc.mp hi).2, pow_succ', mul_assoc]
    rw [hsum, add_mul, mul_assoc, ih, fibAB_add_two, pow_succ z (n + 1)]
    ring

/-- **Sums of (a, b)-Lucas numbers weighted by powers of -b.** Let $a, b$ be complex numbers
with $b \ne 0$, and let $(F_n)$ and $(L_n)$ be the $(a, b)$-Fibonacci and $(a, b)$-Lucas
numbers. Then for every integer $n \ge 0$,
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2i+1} = F_{2n+2}
\quad\text{and}\quad \sum_{i=0}^{n} (-b)^{n-i} L_{2i} = F_{2n+1} + (-b)^n.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 5(a). -/
theorem sum_neg_b_pow_lucasAB (a b : ℂ) (hb : b ≠ 0)
    (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * i + 1) =
      fibAB a b (2 * n + 2)) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * i) =
      fibAB a b (2 * n + 1) + (-b) ^ n) := by
  have _ := hb
  induction n with
  | zero => simp [fibAB, lucasAB]; ring
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep (f : ℕ → ℂ) :
        ∑ i ∈ Finset.range (n + 2), (-b) ^ (n + 1 - i) * f i =
          -b * (∑ i ∈ Finset.range (n + 1), (-b) ^ (n - i) * f i) + f (n + 1) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp hi), pow_succ', mul_assoc]
    constructor
    · rw [hstep (fun i => lucasAB a b (2 * i + 1)), ih1,
        show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, lucasAB_succ_eq_fibAB_add]
      have hidx : 2 * n + 2 + 2 = 2 * (n + 1) + 2 := by omega
      rw [hidx]
      ring
    · rw [hstep (fun i => lucasAB a b (2 * i)), ih2,
        show 2 * (n + 1) = (2 * n + 1) + 1 by omega, lucasAB_succ_eq_fibAB_add, pow_succ' (-b) n]
      have hidx : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
      rw [hidx]
      ring

/-- **Shifted sums of (a, b)-Lucas numbers weighted by powers of -b.** Let $a, b$ be complex
numbers with $b \ne 0$, and let $(F_n)$ and $(L_n)$ be the $(a, b)$-Fibonacci and $(a, b)$-Lucas
numbers. Then for all integers $m, n \ge 0$,
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2(i+m)+1} = F_{2(n+m)+2} + (-1)^n b^{n+1} F_{2m},$$
and this sum also equals $F_{n+m+1} L_{n+m+1} + (-1)^n b^{n+1} F_m L_m$. If moreover $m \ge 1$,
then
$$\sum_{i=0}^{n} (-b)^{n-i} L_{2(i+m)} = F_{2(n+m)+1} + (-1)^n b^{n+1} F_{2m-1},$$
and this sum also equals $F_{n+m+1} L_{n+m} + (-1)^n b^{n+1} F_m L_{m-1}$.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 5(b). -/
theorem sum_neg_b_pow_lucasAB_shift (a b : ℂ) (hb : b ≠ 0)
    (m n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * (i + m) + 1) =
      fibAB a b (2 * (n + m) + 2) +
        (-1) ^ n * b ^ (n + 1) * fibAB a b (2 * m) ∧
    ∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * (i + m) + 1) =
      fibAB a b (n + m + 1) * lucasAB a b (n + m + 1) +
        (-1) ^ n * b ^ (n + 1) * fibAB a b m * lucasAB a b m) ∧
    (1 ≤ m →
      ∑ i ∈ Finset.range (n + 1),
          (-b) ^ (n - i) * lucasAB a b (2 * (i + m)) =
        fibAB a b (2 * (n + m) + 1) +
          (-1) ^ n * b ^ (n + 1) * fibAB a b (2 * m - 1) ∧
      ∑ i ∈ Finset.range (n + 1),
          (-b) ^ (n - i) * lucasAB a b (2 * (i + m)) =
        fibAB a b (n + m + 1) * lucasAB a b (n + m) +
          (-1) ^ n * b ^ (n + 1) * fibAB a b m * lucasAB a b (m - 1)) := by
  have _ := hb
  have hstep (f : ℕ → ℂ) (k : ℕ) :
      ∑ i ∈ Finset.range (k + 2), (-b) ^ (k + 1 - i) * f i =
        -b * (∑ i ∈ Finset.range (k + 1), (-b) ^ (k - i) * f i) + f (k + 1) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp hi), pow_succ', mul_assoc]
  have hodd : ∑ i ∈ Finset.range (n + 1),
      (-b) ^ (n - i) * lucasAB a b (2 * (i + m) + 1) =
      fibAB a b (2 * (n + m) + 2) + (-1) ^ n * b ^ (n + 1) * fibAB a b (2 * m) := by
    induction n with
    | zero =>
      simp only [Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, Nat.zero_add, pow_one]
      exact lucasAB_succ_eq_fibAB_add a b (2 * m)
    | succ k ih =>
      rw [hstep (fun i => lucasAB a b (2 * (i + m) + 1)) k, ih,
        show 2 * (k + 1 + m) + 1 = (2 * (k + m) + 2) + 1 by omega, lucasAB_succ_eq_fibAB_add,
        show 2 * (k + m) + 2 + 2 = 2 * (k + 1 + m) + 2 by omega,
        pow_succ (-1 : ℂ) k, pow_succ b (k + 1)]
      ring
  constructor
  · refine ⟨hodd, ?_⟩
    rw [hodd, show 2 * (n + m) + 2 = 2 * (n + m + 1) by omega, fibAB_two_mul, fibAB_two_mul]
    ring
  · intro hm
    clear hodd
    have heven : ∑ i ∈ Finset.range (n + 1),
        (-b) ^ (n - i) * lucasAB a b (2 * (i + m)) =
        fibAB a b (2 * (n + m) + 1) + (-1) ^ n * b ^ (n + 1) * fibAB a b (2 * m - 1) := by
      induction n with
      | zero =>
        simp only [Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, Nat.zero_add, pow_one]
        have h2m := lucasAB_succ_eq_fibAB_add a b (2 * m - 1)
        rw [show 2 * m - 1 + 1 = 2 * m by omega, show 2 * m - 1 + 2 = 2 * m + 1 by omega] at h2m
        exact h2m
      | succ k ih =>
        rw [hstep (fun i => lucasAB a b (2 * (i + m))) k, ih,
          show 2 * (k + 1 + m) = (2 * (k + m) + 1) + 1 by omega, lucasAB_succ_eq_fibAB_add,
          show 2 * (k + m) + 1 + 2 = 2 * (k + 1 + m) + 1 by omega,
          pow_succ (-1 : ℂ) k, pow_succ b (k + 1)]
        ring
    refine ⟨heven, ?_⟩
    rw [heven, fibAB_two_mul_add_one a b (n + m),
      show 2 * m - 1 = 2 * (m - 1) + 1 by omega, fibAB_two_mul_add_one a b (m - 1),
      show m - 1 + 1 = m by omega, neg_pow b (n + m), neg_pow b (m - 1)]
    have hnm : n + m = n + 1 + (m - 1) := by omega
    rw [hnm, pow_add (-1 : ℂ) (n + 1) (m - 1), pow_add b (n + 1) (m - 1), pow_succ (-1 : ℂ) n]
    ring

/-- **Alternating sums of Fibonacci and Lucas numbers.** Let $(F_n)$ and $(L_n)$ be the
Fibonacci and Lucas numbers, that is, the $(1, 1)$-Fibonacci and $(1, 1)$-Lucas numbers, viewed
as complex numbers. Then for every integer $n \ge 0$,
$$\sum_{i=0}^{n} (-1)^i F_{2i} = \frac{(-1)^n L_{2n+1} - 1}{5}, \qquad
\sum_{i=0}^{n} (-1)^i L_{2i} = (-1)^n F_{2n+1} + 1,$$
$$\sum_{i=0}^{n} (-1)^i F_{2i+1} = \frac{(-1)^n L_{2n+2} + 2}{5}, \qquad
\sum_{i=0}^{n} (-1)^i L_{2i+1} = (-1)^n F_{2n+2}.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Theorem 10(b). -/
theorem sum_neg_one_pow_fib (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * fibAB 1 1 (2 * i) =
      ((-1) ^ n * lucasAB 1 1 (2 * n + 1) - 1) / 5) ∧
    (∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * lucasAB 1 1 (2 * i) =
      (-1) ^ n * fibAB 1 1 (2 * n + 1) + 1) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ i * fibAB 1 1 (2 * i + 1) =
      ((-1) ^ n * lucasAB 1 1 (2 * n + 2) + 2) / 5) ∧
    (∑ i ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ i * lucasAB 1 1 (2 * i + 1) =
      (-1) ^ n * fibAB 1 1 (2 * n + 2)) := by
  have hfib (k : ℕ) : fibAB 1 1 (k + 1) = (lucasAB 1 1 (k + 2) + lucasAB 1 1 k) / 5 := by
    apply (eq_div_iff (by norm_num)).2
    have h := fibAB_succ_mul_disc 1 1 k
    norm_num at h
    linear_combination h
  have hluc (k : ℕ) : lucasAB 1 1 (k + 1) = fibAB 1 1 (k + 2) + fibAB 1 1 k := by
    simpa only [one_mul] using lucasAB_succ_eq_fibAB_add 1 1 k
  induction n with
  | zero => norm_num [fibAB, lucasAB]
  | succ n ih =>
    obtain ⟨hFe, hLe, hFo, hLo⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, hFe, Nat.mul_succ, hfib (2 * n + 1), pow_succ]
      ring
    · rw [Finset.sum_range_succ, hLe, Nat.mul_succ, hluc (2 * n + 1), pow_succ]
      ring
    · rw [Finset.sum_range_succ, hFo, Nat.mul_succ, hfib (2 * n + 2), pow_succ]
      ring
    · rw [Finset.sum_range_succ, hLo, Nat.mul_succ, hluc (2 * n + 2), pow_succ]
      ring

/-- **Alternating sums of even-indexed k-Lucas numbers.** Let $k$ be a complex number, and let
$(F_{k,n})$ and $(L_{k,n})$ be the $k$-Fibonacci and $k$-Lucas numbers, that is, the
$(k, 1)$-Fibonacci and $(k, 1)$-Lucas numbers. Then for all integers $m \ge 1$ and $n \ge 0$,
$$\sum_{i=0}^{n} (-1)^i L_{k,2(i+m)} = (-1)^n F_{k,2(n+m)+1} + F_{k,2m-1}.$$

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Corollary 9. -/
theorem sum_neg_one_pow_k_lucasAB (k : ℂ) (m n : ℕ)
    (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ i * lucasAB k 1 (2 * (i + m)) =
      (-1) ^ n * fibAB k 1 (2 * (n + m) + 1) + fibAB k 1 (2 * m - 1) := by
  have h := ((sum_neg_b_pow_lucasAB_shift k 1 one_ne_zero m n).2 hm).1
  have hmul := congrArg (fun z : ℂ => (-1 : ℂ) ^ n * z) h
  have hsign2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul n).neg_one_pow
  rw [Finset.mul_sum] at hmul
  have hlhs : ∑ i ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n - i) * lucasAB k 1 (2 * (i + m))) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℂ) ^ i * lucasAB k 1 (2 * (i + m)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - i) = (-1 : ℂ) ^ i := by
      have h1 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n - i) * (-1 : ℂ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi']
      have h2 : (-1 : ℂ) ^ (n - i) * (-1 : ℂ) ^ (n - i) = 1 := by
        rw [← pow_add, ← two_mul]
        exact (even_two_mul (n - i)).neg_one_pow
      rw [h1]
      linear_combination (-1 : ℂ) ^ i * h2
    rw [← mul_assoc, hpow]
  rw [hlhs] at hmul
  rw [hmul, one_pow, mul_one]
  linear_combination fibAB k 1 (2 * m - 1) * hsign2

/-- **Lemma 6**: `H_m^{a,b}((-b)ⁿ, 0) = (-1)ⁿ b^{n+1} F_{m-1}^{a,b}`,
stated for `m + 1` (every `m ≥ 1`) and, for `b ≠ 0`, at
`m = 0` with the backward value `F_{-1} = 1/b`.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Lemma 6. -/
theorem horadamAB_neg_pow_zero (a b : ℂ) (n : ℕ) :
    (∀ m : ℕ, horadamAB a b ((-b) ^ n) 0 (m + 1) =
        (-1) ^ n * b ^ (n + 1) * fibAB a b m) ∧
      (b ≠ 0 → horadamAB a b ((-b) ^ n) 0 0 = (-1) ^ n * b ^ (n + 1) * b⁻¹) := by
  constructor
  · intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [horadamAB, fibAB]
    | one =>
      simp only [horadamAB, fibAB, mul_zero, zero_add, mul_one]
      rw [neg_pow b n, pow_succ b n]
      ring
    | more m ih₀ ih₁ =>
      rw [horadamAB_add_two a b ((-b) ^ n) 0 (m + 1), ih₁, ih₀, fibAB_add_two]
      ring
  · intro hb
    simp only [horadamAB]
    rw [neg_pow b n, pow_succ b n, mul_assoc, mul_inv_cancel_right₀ hb]

/-- **Theorem 3**: with `α, β` the roots of `x² - ax - b`,
`𝓕_{a,b} = α^Ω ∗ β^Ω`, `𝓛_{a,b} = α^Ω ⊔ β^Ω`, and `±γ` the
roots of `x² + b` (so `𝓕_{0,-b} = γ^Ω ∗ (-γ)^Ω`):
(i) `𝓕_{a,b}(p^m) = F_{m+1}^{a,b}` and `𝓛_{a,b}(p^m) = 1` for
`m = 0`, `L_m^{a,b}` for `m > 0`; (ii) `[𝓕/𝓛]_D = 𝓕_{0,-b}`, as
`𝓕_{a,b} = 𝓛_{a,b} ∗ 𝓕_{0,-b}`, and
`[𝓛/𝓕]_U = 𝓗^{(0)}_{a,b} = μ_a ∗ 𝓕_{a,b}`, as
`𝓛_{a,b} = 𝓕_{a,b} ⊔ 𝓗^{(0)}_{a,b}` and
`𝓗^{(0)}_{a,b} = μ_a ∗ 𝓕_{a,b}`, where
`𝓗^{(0)}_{a,b}(p^m) = H_m^{a,b}(1, 0)` and `μ_a(p^m)` is
`1, -a, 0` for `m = 0, 1, ≥ 2`.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Theorem 3. -/
theorem fibLucas_arithmeticFunction_identities (a b α β γ : ℂ)
    (hsum : α + β = a) (hprod : α * β = -b) (hγ : γ ^ 2 = -b) :
    (∀ p m : ℕ, p.Prime →
        (powOmega α * powOmega β) (p ^ m) = fibAB a b (m + 1) ∧
          unitaryConv (powOmega α) (powOmega β) (p ^ m) =
            if m = 0 then 1 else lucasAB a b m) ∧
      powOmega α * powOmega β =
        unitaryConv (powOmega α) (powOmega β) * (powOmega γ * powOmega (-γ)) ∧
      unitaryConv (powOmega α) (powOmega β) =
        unitaryConv (powOmega α * powOmega β)
          (multiplicativeOfPrimePowers (horadamAB a b 1 0)) ∧
      multiplicativeOfPrimePowers (horadamAB a b 1 0) =
        multiplicativeOfPrimePowers (fun m => if m = 0 then 1 else if m = 1 then -a else 0) *
          (powOmega α * powOmega β) := by
  have hF_pp (p m : ℕ) (hp : p.Prime) :
      (powOmega α * powOmega β) (p ^ m) = fibAB a b (m + 1) := by
    rw [dirichlet_mul_prime_pow _ _ hp m, fibAB_succ_eq_sum_pow a b α β hsum hprod m]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MetaMathlibExt.powOmega_prime_pow α hp, MetaMathlibExt.powOmega_prime_pow β hp]
  have hL_pp (p m : ℕ) (hp : p.Prime) :
      unitaryConv (powOmega α) (powOmega β) (p ^ m) = if m = 0 then 1 else lucasAB a b m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte]
      rw [MetaMathlibExt.unitaryConv_prime_pow _ _ hp hm, MetaMathlibExt.powOmega_one,
        MetaMathlibExt.powOmega_one, MetaMathlibExt.powOmega_prime_pow α hp,
        MetaMathlibExt.powOmega_prime_pow β hp, one_mul, mul_one,
        lucasAB_eq_add_pow a b α β hsum hprod m, add_comm]
  have hγ_pp (p k : ℕ) (hp : p.Prime) :
      (powOmega γ * powOmega (-γ)) (p ^ k) = if Even k then (-b) ^ (k / 2) else 0 := by
    rw [dirichlet_mul_prime_pow _ _ hp k]
    have hcongr : ∑ j ∈ Finset.range (k + 1), powOmega γ (p ^ j) * powOmega (-γ) (p ^ (k - j)) =
        γ ^ k * ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ (k - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [MetaMathlibExt.powOmega_prime_pow γ hp, MetaMathlibExt.powOmega_prime_pow (-γ) hp,
        neg_pow γ (k - j)]
      calc
        γ ^ j * ((-1 : ℂ) ^ (k - j) * γ ^ (k - j)) =
            (γ ^ j * γ ^ (k - j)) * (-1 : ℂ) ^ (k - j) := by ring
        _ = γ ^ k * (-1 : ℂ) ^ (k - j) := by rw [← pow_add, Nat.add_sub_of_le hj']
    rw [hcongr]
    have hsum_alt : ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - j) =
        if Even r then 1 else 0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
        have hshift : ∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r + 1 - j) =
            -(∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Nat.succ_sub (Finset.mem_range_succ_iff.mp hj), pow_succ]
          ring
        rw [hshift, ih]
        by_cases hr : Even r
        · have hnr : ¬ Even (r + 1) := by simp [Nat.even_add_one, hr]
          simp [hr, hnr]
        · have hr' : Even (r + 1) := by simp [Nat.even_add_one, hr]
          simp [hr, hr']
    rw [hsum_alt k]
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, mul_one]
      obtain ⟨r, rfl⟩ := hk
      rw [show r + r = 2 * r by omega, Nat.mul_div_right r (by omega), pow_mul, hγ]
    · simp [hk]
  have hmF : (powOmega α * powOmega β).IsMultiplicative :=
    (MetaMathlibExt.isMultiplicative_powOmega α).mul (MetaMathlibExt.isMultiplicative_powOmega β)
  have hmL : (unitaryConv (powOmega α) (powOmega β)).IsMultiplicative :=
    MetaMathlibExt.isMultiplicative_unitaryConv
      (MetaMathlibExt.isMultiplicative_powOmega α) (MetaMathlibExt.isMultiplicative_powOmega β)
  have hmγ : (powOmega γ * powOmega (-γ)).IsMultiplicative :=
    (MetaMathlibExt.isMultiplicative_powOmega γ).mul (MetaMathlibExt.isMultiplicative_powOmega (-γ))
  have hmH : (multiplicativeOfPrimePowers (horadamAB a b 1 0)).IsMultiplicative :=
    MetaMathlibExt.isMultiplicative_multiplicativeOfPrimePowers _
  have hmμ : (multiplicativeOfPrimePowers
      (fun m => if m = 0 then 1 else if m = 1 then -a else 0)).IsMultiplicative :=
    MetaMathlibExt.isMultiplicative_multiplicativeOfPrimePowers _
  have hH_add (m : ℕ) : horadamAB a b 1 0 m + fibAB a b (m + 1) = lucasAB a b m := by
    induction m using Nat.twoStepInduction with
    | zero => simp [horadamAB, fibAB, lucasAB]; ring
    | one => simp [horadamAB, fibAB, lucasAB]
    | more m ih₀ ih₁ =>
      rw [horadamAB_add_two, fibAB_add_two a b (m + 1), lucasAB_add_two]
      linear_combination a * ih₁ + b * ih₀
  have hH_sub (m : ℕ) : horadamAB a b 1 0 m = fibAB a b (m + 1) - a * fibAB a b m := by
    induction m using Nat.twoStepInduction with
    | zero => simp [horadamAB, fibAB]
    | one => simp [horadamAB, fibAB]
    | more m ih₀ ih₁ =>
      rw [horadamAB_add_two, ih₁, ih₀, fibAB_add_two a b (m + 1),
        show m + 1 + 1 = m + 2 from rfl, fibAB_add_two a b m]
      ring
  refine ⟨fun p m hp => ⟨hF_pp p m hp, hL_pp p m hp⟩, ?_, ?_, ?_⟩
  · refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmF _
      (hmL.mul hmγ)).mpr fun p m hp => ?_
    rw [hF_pp p m hp, dirichlet_mul_prime_pow _ _ hp m]
    have hcongr : ∑ j ∈ Finset.range (m + 1),
        unitaryConv (powOmega α) (powOmega β) (p ^ j) * (powOmega γ * powOmega (-γ)) (p ^ (m - j))
        = ∑ j ∈ Finset.range (m + 1),
          (if j = 0 then 1 else lucasAB a b j) * (if Even (m - j) then (-b) ^ ((m - j) / 2) else 0)
        := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hL_pp p j hp, hγ_pp p (m - j) hp]
    rw [hcongr]
    clear hcongr
    induction m using Nat.twoStepInduction with
    | zero => simp [fibAB]
    | one =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [fibAB, lucasAB]
    | more m ih₀ _ =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self]
      have hsub1 : m + 2 - (m + 1) = 1 := by omega
      rw [hsub1]
      have hne1 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hne2 : m + 2 ≠ 0 := Nat.succ_ne_zero (m + 1)
      have hnot1 : ¬ Even (1 : ℕ) := by decide
      have he0 : Even (0 : ℕ) := by decide
      simp only [hne1, hne2, hnot1, he0, ↓reduceIte, mul_zero, add_zero, Nat.zero_div,
        pow_zero, mul_one]
      have hscale : ∑ j ∈ Finset.range (m + 1),
          (if j = 0 then 1 else lucasAB a b j) *
            (if Even (m + 2 - j) then (-b) ^ ((m + 2 - j) / 2) else 0) =
          -b * ∑ j ∈ Finset.range (m + 1),
            (if j = 0 then 1 else lucasAB a b j) *
              (if Even (m - j) then (-b) ^ ((m - j) / 2) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdiff : m + 2 - j = (m - j) + 2 := by omega
        rw [hdiff]
        by_cases he : Even (m - j)
        · have he2 : Even (m - j + 2) := he.add (by decide)
          have hdiv : (m - j + 2) / 2 = (m - j) / 2 + 1 := by omega
          simp only [he, he2, ↓reduceIte, hdiv, pow_succ]
          ring
        · have hne2' : ¬ Even (m - j + 2) := fun h => he ((Nat.even_add.mp h).mpr (by decide))
          simp [he, hne2']
      rw [hscale, ← ih₀, lucasAB_succ_eq_fibAB_add a b (m + 1)]
      ring
  · refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmL _
      (MetaMathlibExt.isMultiplicative_unitaryConv hmF hmH)).mpr fun p m hp => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [hL_pp p m hp, MetaMathlibExt.unitaryConv_prime_pow _ _ hp hm, hmF.map_one,
        MetaMathlibExt.multiplicativeOfPrimePowers_one,
        MetaMathlibExt.multiplicativeOfPrimePowers_prime_pow _ hp hm, hF_pp p m hp]
      simp only [hm, ↓reduceIte, one_mul, mul_one]
      exact (hH_add m).symm
  · refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmH _
      (hmμ.mul hmF)).mpr fun p m hp => ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [MetaMathlibExt.multiplicativeOfPrimePowers_prime_pow _ hp (Nat.succ_ne_zero k),
        dirichlet_mul_prime_pow _ _ hp (k + 1)]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hzero : ∑ j ∈ Finset.range k,
          multiplicativeOfPrimePowers
            (fun m => if m = 0 then 1 else if m = 1 then -a else 0) (p ^ (j + 1 + 1)) *
            (powOmega α * powOmega β) (p ^ (k + 1 - (j + 1 + 1))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [MetaMathlibExt.multiplicativeOfPrimePowers_prime_pow _ hp (by omega)]
        simp
      rw [hzero, zero_add, pow_zero, MetaMathlibExt.multiplicativeOfPrimePowers_one,
        show (0 + 1 : ℕ) = 1 from rfl,
        MetaMathlibExt.multiplicativeOfPrimePowers_prime_pow _ hp one_ne_zero,
        Nat.sub_zero, Nat.add_sub_cancel, hF_pp p (k + 1) hp, hF_pp p k hp]
      simp only [one_ne_zero, ↓reduceIte, one_mul]
      rw [hH_sub (k + 1)]
      ring

/-- **Theorem 13**: for the roots `α, β` of `x² - ax - b`,
neither a zero of `x² - cx - d`,
`∑_{i=1}^n L_{n-i}^{a,b} F_i^{c,d} =
(α^{n+1} - α F_{n+1}^{c,d} - d F_n^{c,d})/(α² - cα - d) +
(β^{n+1} - β F_{n+1}^{c,d} - d F_n^{c,d})/(β² - cβ - d)`.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Theorem 13. -/
theorem sum_lucasAB_mul_fibAB (a b c d α β : ℂ) (hsum : α + β = a)
    (hprod : α * β = -b) (hα : α ^ 2 - c * α - d ≠ 0) (hβ : β ^ 2 - c * β - d ≠ 0)
    (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, lucasAB a b (n - i) * fibAB c d i =
      (α ^ (n + 1) - α * fibAB c d (n + 1) - d * fibAB c d n) / (α ^ 2 - c * α - d) +
        (β ^ (n + 1) - β * fibAB c d (n + 1) - d * fibAB c d n) / (β ^ 2 - c * β - d) := by
  have hcongr : ∑ i ∈ Finset.Icc 1 n, lucasAB a b (n - i) * fibAB c d i =
      (∑ i ∈ Finset.Icc 1 n, α ^ (n - i) * fibAB c d i) +
        ∑ i ∈ Finset.Icc 1 n, β ^ (n - i) * fibAB c d i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lucasAB_eq_add_pow a b α β hsum hprod (n - i), add_mul]
  rw [hcongr, sum_pow_mul_fibAB_all c d α hα n, sum_pow_mul_fibAB_all c d β hβ n]

/-- **Theorem 15** (Szakács): `Δ ∑_{i=0}^n F_i F_{n-i} =
(n + 1) L_n - 2 F_{n+1}` with `Δ = a² + 4b`, for the
`(a, b)`-Fibonacci and Lucas numbers. The paper's
hypothesis `Δ ≠ 0` is dropped: at `Δ = 0` both sides
vanish.

Source: Emil Daniel Schwab, "Fibonacci Numbers
via Dirichlet Convolution and Lucas Numbers via
Unitary Convolution", Journal of Integer Sequences 28
(2025), Article 25.1.7, Theorem 15, quoting
T. Szakács, "Convolution of second order linear
recursive sequences II", Communications in
Mathematics 25 (2017), 137–148, Theorem 4. -/
theorem disc_mul_sum_fibAB_mul_fibAB (a b : ℂ) (n : ℕ) :
    (a ^ 2 + 4 * b) * ∑ i ∈ Finset.range (n + 1), fibAB a b i * fibAB a b (n - i) =
      (n + 1) * lucasAB a b n - 2 * fibAB a b (n + 1) := by
  let S (k : ℕ) : ℂ := ∑ i ∈ Finset.range (k + 1), fibAB a b i * fibAB a b (k - i)
  change (a ^ 2 + 4 * b) * S n = _
  have hS_rec (k : ℕ) : S (k + 2) = a * S (k + 1) + b * S k + fibAB a b (k + 1) := by
    have hS1 : S (k + 1) = ∑ i ∈ Finset.range (k + 1), fibAB a b (i + 1) * fibAB a b (k - i) := by
      dsimp only [S]
      rw [Finset.sum_range_succ']
      simp only [fibAB_zero, zero_mul, add_zero, Nat.add_sub_add_right]
    have hS2 : S (k + 2) =
        (∑ i ∈ Finset.range (k + 1), fibAB a b (i + 1 + 1) * fibAB a b (k - i)) +
          fibAB a b (k + 1) := by
      dsimp only [S]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [fibAB_zero, zero_mul, add_zero, Nat.add_sub_add_right, Nat.sub_zero]
      rw [show k + 2 - 1 = k + 1 by omega, fibAB_one, one_mul]
    have htail : ∑ i ∈ Finset.range (k + 1), fibAB a b (i + 1 + 1) * fibAB a b (k - i) =
        a * (∑ i ∈ Finset.range (k + 1), fibAB a b (i + 1) * fibAB a b (k - i)) +
          b * S k := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show i + 1 + 1 = i + 2 by omega, fibAB_add_two]
      ring
    rw [hS2, htail, ← hS1]
  induction n using Nat.twoStepInduction with
  | zero => simp [S, fibAB, lucasAB]
  | one =>
    have hS1 : S 1 = 0 := by
      simp [S, Finset.sum_range_succ, fibAB]
    have hF2 : fibAB a b 2 = a := by simp [fibAB]
    rw [hS1, mul_zero, hF2, lucasAB_one]
    push_cast
    ring
  | more k ih₀ ih₁ =>
    rw [hS_rec k, mul_add, mul_add, mul_left_comm (a ^ 2 + 4 * b) a,
      mul_left_comm (a ^ 2 + 4 * b) b, ih₁, ih₀, fibAB_succ_mul_disc a b k,
      lucasAB_add_two a b k, fibAB_add_two a b (k + 1)]
    push_cast
    ring

end MathlibExt.NumberTheory.Recurrences.ABFibonacciIdentitiesWanted
