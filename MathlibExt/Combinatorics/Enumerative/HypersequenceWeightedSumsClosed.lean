/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSumRecurrences
public import MathlibExt.Combinatorics.Enumerative.Hypersequence
public import MathlibExt.NumberTheory.HyperLeonardo
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSumStirling
import MathlibExt.Combinatorics.Enumerative.HypersequenceBinomial
import MathlibExt.Combinatorics.Enumerative.HypersequenceLucasClosedForm
import MathlibExt.Combinatorics.Enumerative.HypersequenceWeightedSums
import MathlibExt.NumberTheory.Recurrences.HyperFibonacciBinomial

/-!
# Closed forms for power-weighted sums of hypersequences, Fibonacci, and Lucas numbers

Proves all 7 remaining `theorem_wanted` results from Parisse (2024) in
`WantedExt.Combinatorics.Enumerative.HypersequenceWeightedSumsWanted`:

1. `fib_add_two_mul_eq_sum_choose` (Corollary 1)
2. `hyperFibonacci_recurrence` (Theorem 4, Equation (2.9))
3. `sum_pow_mul_hypersequence_eq` (Theorem 9, Equations (3.7) and (3.8))
4. `sum_pow_mul_eq` (Corollary 3)
5. `carlitzSum_deriv_and_recurrence` (Corollary 4, Equation (3.38))
6. `sum_pow_mul_fib_eq` (Theorem 10, Equation (4.7))
7. `sum_pow_mul_lucas_eq` (Theorem 11, Equation (4.9))

## References

* Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
  INTEGERS 24 (2024), Article A70.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem hyperFibonacci_eq_hypersequence_aux (r n : ℕ) :
    hyperFibonacci r n = hypersequence Nat.fib r n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp [hyperFibonacci, hypersequence, ih]

private theorem hypersequence_natCast (a : ℕ → ℕ) (r n : ℕ) :
    hypersequence (fun k => (a k : ℂ)) r n = ((hypersequence a r n : ℕ) : ℂ) := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih => simp only [hypersequence_succ, Nat.cast_sum, ih]

/-- **Fibonacci numbers as binomially weighted sums.** Let $F_k$ denote the $k$th Fibonacci
number. For every natural number $r \ge 1$ and every natural number $n$,
$$F_{n+2r} = \sum_{k=0}^{n} \binom{n + r - 1 - k}{r - 1} F_k +
\sum_{k=0}^{r-1} \binom{n + k - 1}{k} F_{2(r-k)}$$
and
$$F_{n+2r} = \sum_{k=0}^{n} \binom{r + k - 1}{k} F_{n-k} +
\sum_{k=0}^{r-1} \binom{n + k - 1}{k} F_{2(r-k)}.$$

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Corollary 1 (`integers-2024-A70-cor-1`). -/
public theorem fib_add_two_mul_eq_sum_choose {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Nat.fib (n + 2 * r) = ∑ k ∈ range (n + 1), (n + r - 1 - k).choose (r - 1) * Nat.fib k +
        ∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) ∧
      Nat.fib (n + 2 * r) = ∑ k ∈ range (n + 1), (r + k - 1).choose k * Nat.fib (n - k) +
        ∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) := by
  have hsub := hyperFibonacci_eq_fib_sub_sum r n
  have hnat : Nat.fib (n + 2 * r) =
      hyperFibonacci r n + ∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) := by
    have hz : (Nat.fib (n + 2 * r) : ℤ) =
        (hyperFibonacci r n : ℤ) +
          ((∑ k ∈ range r, (n + k - 1).choose k * Nat.fib (2 * (r - k)) : ℕ) : ℤ) := by
      simp only [Nat.cast_sum, Nat.cast_mul] at hsub ⊢
      linarith
    exact_mod_cast hz
  have hbin := hypersequence_eq_sum_choose (fun k => (Nat.fib k : ℂ)) hr n
  rw [hypersequence_natCast, ← hyperFibonacci_eq_hypersequence_aux] at hbin
  have h1 : hyperFibonacci r n =
      ∑ k ∈ range (n + 1), (n + r - 1 - k).choose (r - 1) * Nat.fib k := by
    have hc : ((hyperFibonacci r n : ℕ) : ℂ) =
        ((∑ k ∈ range (n + 1), (n + r - 1 - k).choose (r - 1) * Nat.fib k : ℕ) : ℂ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using hbin.1
    exact_mod_cast hc
  have h2 : hyperFibonacci r n =
      ∑ k ∈ range (n + 1), (r + k - 1).choose k * Nat.fib (n - k) := by
    have hc : ((hyperFibonacci r n : ℕ) : ℂ) =
        ((∑ k ∈ range (n + 1), (r + k - 1).choose k * Nat.fib (n - k) : ℕ) : ℂ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using hbin.2
    exact_mod_cast hc
  exact ⟨by rw [← h1]; exact hnat, by rw [← h2]; exact hnat⟩

/-- **Recurrence for the hyperfibonacci numbers.** Let $F^{(r)}_n$ denote the hyperfibonacci
numbers. For all natural numbers $r$ and $n$, $F^{(r)}_0 = 0$, $F^{(r)}_1 = 1$, and
$F^{(r+1)}_{n+2} = F^{(r+1)}_{n+1} + F^{(r+1)}_n + \binom{n+r+1}{r}$.

Equivalently, for $r \ge 1$, $F^{(r)}_{n+2} = F^{(r)}_{n+1} + F^{(r)}_n + \binom{n+r}{r-1}$, the
form in which Parisse quotes this result of Cristea, Martinjak and Urbiha.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 4, Equation (2.9) (`integers-2024-A70-thm-4`). -/
public theorem hyperFibonacci_recurrence (r n : ℕ) :
    hyperFibonacci r 0 = 0 ∧ hyperFibonacci r 1 = 1 ∧
      hyperFibonacci (r + 1) (n + 2) =
        hyperFibonacci (r + 1) (n + 1) + hyperFibonacci (r + 1) n + (n + r + 1).choose r := by
  have h0 : ∀ s, hyperFibonacci s 0 = 0 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => simp [hyperFibonacci_succ, ih]
  have h1 : ∀ s, hyperFibonacci s 1 = 1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => simp [hyperFibonacci_succ, sum_range_succ, h0, ih]
  have hstep (s m : ℕ) :
      hyperFibonacci (s + 1) (m + 1) = hyperFibonacci (s + 1) m + hyperFibonacci s (m + 1) := by
    rw [hyperFibonacci_succ s (m + 1), hyperFibonacci_succ s m, sum_range_succ]
  have hrec : ∀ s m, hyperFibonacci (s + 1) (m + 2) =
      hyperFibonacci (s + 1) (m + 1) + hyperFibonacci (s + 1) m + (m + s + 1).choose s := by
    intro s
    induction s with
    | zero =>
      intro m
      induction m with
      | zero => simp [hyperFibonacci, sum_range_succ, Nat.fib_add_two]
      | succ m ih =>
        have hs2 : hyperFibonacci 1 (m + 3) = hyperFibonacci 1 (m + 2) + Nat.fib (m + 3) :=
          hstep 0 (m + 2)
        have hs1 : hyperFibonacci 1 (m + 2) = hyperFibonacci 1 (m + 1) + Nat.fib (m + 2) :=
          hstep 0 (m + 1)
        have hs0 : hyperFibonacci 1 (m + 1) = hyperFibonacci 1 m + Nat.fib (m + 1) :=
          hstep 0 m
        have hih : hyperFibonacci 1 (m + 2) =
            hyperFibonacci 1 (m + 1) + hyperFibonacci 1 m + 1 := by
          simpa only [Nat.add_zero, Nat.choose_zero_right] using ih
        have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        change hyperFibonacci 1 (m + 3) =
          hyperFibonacci 1 (m + 2) + hyperFibonacci 1 (m + 1) + (m + 1 + 0 + 1).choose 0
        simp only [Nat.choose_zero_right]
        omega
    | succ s ihs =>
      intro m
      induction m with
      | zero =>
        have hs1 : hyperFibonacci (s + 2) 2 =
            hyperFibonacci (s + 2) 1 + hyperFibonacci (s + 1) 2 := hstep (s + 1) 1
        have hih := ihs 0
        have ha1 := h1 (s + 2)
        have ha0 := h0 (s + 2)
        have hb1 := h1 (s + 1)
        have hb0 := h0 (s + 1)
        simp only [zero_add, Nat.choose_succ_self_right] at hih ⊢
        change hyperFibonacci (s + 2) 2 =
          hyperFibonacci (s + 2) 1 + hyperFibonacci (s + 2) 0 + (s + 1 + 1)
        omega
      | succ m ihm =>
        have hs2 : hyperFibonacci (s + 2) (m + 3) =
            hyperFibonacci (s + 2) (m + 2) + hyperFibonacci (s + 1) (m + 3) :=
          hstep (s + 1) (m + 2)
        have hs1 : hyperFibonacci (s + 2) (m + 2) =
            hyperFibonacci (s + 2) (m + 1) + hyperFibonacci (s + 1) (m + 2) :=
          hstep (s + 1) (m + 1)
        have hs0 : hyperFibonacci (s + 2) (m + 1) =
            hyperFibonacci (s + 2) m + hyperFibonacci (s + 1) (m + 1) :=
          hstep (s + 1) m
        have hihm : hyperFibonacci (s + 2) (m + 2) =
            hyperFibonacci (s + 2) (m + 1) + hyperFibonacci (s + 2) m +
              (m + (s + 1) + 1).choose (s + 1) := ihm
        have hihs : hyperFibonacci (s + 1) (m + 3) =
            hyperFibonacci (s + 1) (m + 2) + hyperFibonacci (s + 1) (m + 1) +
              (m + 1 + s + 1).choose s := ihs (m + 1)
        have hch : (m + 1 + (s + 1) + 1).choose (s + 1) =
            (m + (s + 1) + 1).choose (s + 1) + (m + 1 + s + 1).choose s := by
          rw [show m + 1 + (s + 1) + 1 = (m + s + 2) + 1 by omega,
            show m + (s + 1) + 1 = m + s + 2 by omega,
            show m + 1 + s + 1 = m + s + 2 by omega,
            Nat.choose_succ_succ, add_comm]
        change hyperFibonacci (s + 2) (m + 3) =
          hyperFibonacci (s + 2) (m + 2) + hyperFibonacci (s + 2) (m + 1) +
            (m + 1 + (s + 1) + 1).choose (s + 1)
        omega
  exact ⟨h0 r, h1 r, hrec r n⟩

/-- **Power-weighted sums of hypersequences.** Let $a$ be a sequence of complex numbers, let
$a^{(r)}_n$ denote its hypersequence of generation $r$, let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum, and let $S(j, m)$ denote the Stirling numbers of the second kind. Then for all
natural numbers $\ell$, $n$ and $r$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell a^{(r)}_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, a^{(r+m+1)}_n$$
and
$$\sum_{k=0}^{n} k^\ell a^{(r)}_k = \sum_{j=0}^{\ell} \binom{\ell}{j}
\Bigl(\sum_{m=0}^{j} (-1)^m\, m!\, S(j, m)\, a^{(r+m+1)}_n\Bigr) (n + 1)^{\ell-j}.$$

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 9, Equations (3.7) and (3.8)
(`integers-2024-A70-thm-9`). -/
public theorem sum_pow_mul_hypersequence_eq (a : ℕ → ℂ) (ℓ n r : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * hypersequence a r k =
        ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 (n + 1) * hypersequence a (r + m + 1) n ∧
      ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * hypersequence a r k =
        ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℂ) *
          (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
            hypersequence a (r + m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
  have hpart1 : ∀ d s, ∑ k ∈ range (n + 1), (k : ℂ) ^ d * hypersequence a s k =
      ∑ m ∈ range (d + 1),
        alternatingBinomialPowerSum d m 1 (n + 1) * hypersequence a (s + m + 1) n := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro s
      rw [sum_pow_mul_hypersequence_recurrence a d s n]
      have hih : (∑ j ∈ range d, (d.choose j : ℂ) *
          ∑ k ∈ range (n + 1), (k : ℂ) ^ j * hypersequence a (s + 1) k) =
          ∑ j ∈ range d, ∑ m ∈ range d, (d.choose j : ℂ) *
            (alternatingBinomialPowerSum j m 1 (n + 1) *
              hypersequence a (s + 1 + m + 1) n) := by
        refine sum_congr rfl fun j hj => ?_
        have hjd : j < d := mem_range.mp hj
        rw [ih j hjd (s + 1), mul_sum]
        refine sum_subset (range_mono (by omega : j + 1 ≤ d)) fun m _ hmnot => ?_
        have hjm : j < m := by
          simp only [mem_range] at hmnot
          omega
        rw [(alternatingBinomialPowerSum_eq_sum_stirlingSecond 1 (n + 1) j m).2.1 hjm,
          zero_mul, mul_zero]
      rw [hih, sum_comm]
      have hinner : ∀ m ∈ range d,
          (∑ j ∈ range d, (d.choose j : ℂ) *
              (alternatingBinomialPowerSum j m 1 (n + 1) *
                hypersequence a (s + 1 + m + 1) n)) =
            -alternatingBinomialPowerSum d (m + 1) 1 (n + 1) *
              hypersequence a (s + (m + 1) + 1) n := by
        intro m hm
        have hmd : m < d := mem_range.mp hm
        have hico : (∑ j ∈ range d, (d.choose j : ℂ) *
            alternatingBinomialPowerSum j m 1 (n + 1)) =
            ∑ j ∈ Ico m d, (d.choose j : ℂ) * alternatingBinomialPowerSum j m 1 (n + 1) := by
          symm
          refine sum_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun j hj hjnot => ?_
          have hjm : j < m := by
            simp only [mem_range, mem_Ico] at hj hjnot
            omega
          rw [(alternatingBinomialPowerSum_eq_sum_stirlingSecond 1 (n + 1) j m).2.1 hjm, mul_zero]
        have hrec := (alternatingBinomialPowerSum_recurrences 1 (n + 1) d m).2.2.1
        simp only [one_pow, mul_one] at hrec
        calc
          (∑ j ∈ range d, (d.choose j : ℂ) *
              (alternatingBinomialPowerSum j m 1 (n + 1) *
                hypersequence a (s + 1 + m + 1) n))
              = (∑ j ∈ range d, (d.choose j : ℂ) *
                  alternatingBinomialPowerSum j m 1 (n + 1)) *
                  hypersequence a (s + (m + 1) + 1) n := by
                rw [sum_mul]
                refine sum_congr rfl fun j _ => ?_
                rw [show s + 1 + m + 1 = s + (m + 1) + 1 by omega]
                ring
          _ = -alternatingBinomialPowerSum d (m + 1) 1 (n + 1) *
                hypersequence a (s + (m + 1) + 1) n := by
                rw [hico, hrec, neg_neg]
      rw [sum_congr rfl hinner, sum_range_succ']
      have hm0 : alternatingBinomialPowerSum d 0 1 (n + 1) = ((n : ℂ) + 1) ^ d := by
        simp [alternatingBinomialPowerSum]
      simp only [neg_mul, sum_neg_distrib, sub_neg_eq_add, hm0, Nat.add_zero]
      ring
  refine ⟨hpart1 ℓ r, ?_⟩
  rw [hpart1 ℓ r]
  calc
    (∑ m ∈ range (ℓ + 1),
        alternatingBinomialPowerSum ℓ m 1 (n + 1) * hypersequence a (r + m + 1) n)
        = ∑ m ∈ range (ℓ + 1), ∑ j ∈ range (ℓ + 1),
            ((ℓ.choose j : ℂ) * (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
              hypersequence a (r + m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
          refine sum_congr rfl fun m _ => ?_
          rw [(alternatingBinomialPowerSum_eq_sum_stirlingSecond 1 (n + 1) ℓ m).1, sum_mul]
          have hext : (∑ j ∈ Icc m ℓ,
              (ℓ.choose j : ℂ) * (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
                1 ^ j * ((n : ℂ) + 1) ^ (ℓ - j) * hypersequence a (r + m + 1) n) =
              ∑ j ∈ range (ℓ + 1),
                ((ℓ.choose j : ℂ) * (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
                  hypersequence a (r + m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
            have hsub : Icc m ℓ ⊆ range (ℓ + 1) := fun j hj =>
              mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
            rw [← sum_subset hsub]
            · refine sum_congr rfl fun j _ => ?_
              rw [one_pow, mul_one]
              ring
            · intro j hj hjnot
              have hjm : j < m := by
                simp only [mem_range, mem_Icc] at hj hjnot
                omega
              simp [Nat.stirlingSecond_eq_zero_of_lt hjm]
          exact hext
    _ = ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℂ) *
          (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
            hypersequence a (r + m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
          rw [sum_comm]
          refine sum_congr rfl fun j hj => ?_
          have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hj)
          rw [mul_sum, sum_mul]
          rw [← sum_subset (range_mono (by omega : j + 1 ≤ ℓ + 1))]
          · refine sum_congr rfl fun m _ => by ring
          · intro m _ hmnot
            have hjm : j < m := by
              simp only [mem_range] at hmnot
              omega
            simp [Nat.stirlingSecond_eq_zero_of_lt hjm]

/-- **Power-weighted sums of a sequence via its hypersequences.** Let $a$ be a sequence of complex
numbers, let $a^{(r)}_n$ denote its hypersequence of generation $r$, let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum, and let $S(j, m)$ denote the Stirling numbers of the second kind. Then for all
natural numbers $\ell$ and $n$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell a_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, a^{(m+1)}_n$$
and
$$\sum_{k=0}^{n} k^\ell a_k = \sum_{j=0}^{\ell} \binom{\ell}{j}
\Bigl(\sum_{m=0}^{j} (-1)^m\, m!\, S(j, m)\, a^{(m+1)}_n\Bigr) (n + 1)^{\ell-j}.$$

This is the case $r = 0$ of the corresponding identity for $\sum_{k=0}^{n} k^\ell a^{(r)}_k$.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Corollary 3 (`integers-2024-A70-cor-3`). -/
public theorem sum_pow_mul_eq (a : ℕ → ℂ) (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * a k =
        ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 (n + 1) * hypersequence a (m + 1) n ∧
      ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * a k =
        ∑ j ∈ range (ℓ + 1), (ℓ.choose j : ℂ) *
          (∑ m ∈ range (j + 1), (-1) ^ m * (m.factorial : ℂ) * (Nat.stirlingSecond j m : ℂ) *
            hypersequence a (m + 1) n) * ((n : ℂ) + 1) ^ (ℓ - j) := by
  simpa only [hypersequence, zero_add] using sum_pow_mul_hypersequence_eq a ℓ n 0

/-- **Derivative and recurrence of the shifted alternating binomial power sums.** Let
$p_{\ell,m}(x, y) = \sum_{k=0}^{m} (-1)^k \binom{m}{k} (kx + y)^\ell$ and, for a complex number
$n$, let $c_{\ell,m}(n) = p_{\ell,m}(1, n + 1)$. For natural numbers $\ell, m \ge 1$ and every
complex number $n$, the complex derivative of $c_{\ell,m}$ at $n$ is $\ell\, c_{\ell-1,m}(n)$, and
$c_{\ell,m}(n) = (m + n + 1)\, c_{\ell-1,m}(n) - m\, c_{\ell-1,m-1}(n)$.

The variable $n$ is complex here because the paper differentiates in $n$.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Corollary 4, Equation (3.38) (`integers-2024-A70-cor-4`). -/
public theorem carlitzSum_deriv_and_recurrence {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (n : ℂ) :
    deriv (fun z => alternatingBinomialPowerSum ℓ m 1 (z + 1)) n =
        ℓ * alternatingBinomialPowerSum (ℓ - 1) m 1 (n + 1) ∧
      alternatingBinomialPowerSum ℓ m 1 (n + 1) =
        (m + n + 1) * alternatingBinomialPowerSum (ℓ - 1) m 1 (n + 1) -
          m * alternatingBinomialPowerSum (ℓ - 1) (m - 1) 1 (n + 1) := by
  have _ := hm
  constructor
  · unfold alternatingBinomialPowerSum
    rw [mul_sum]
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro k _
    simpa only [id_eq, mul_one, mul_left_comm] using
      (((((hasDerivAt_id n).add_const (1 : ℂ)).const_add ((k : ℂ) * 1)).fun_pow ℓ).const_mul
        ((-1 : ℂ) ^ k * (m.choose k : ℂ)))
  · have h := (alternatingBinomialPowerSum_recurrences 1 (n + 1) ℓ m).2.2.2.2.2.2 hℓ
    simpa only [mul_one, add_assoc] using h

private theorem sum_triangle_sub {M : Type*} [AddCommMonoid M] (ℓ : ℕ) (f : ℕ → ℕ → M) :
    (∑ m ∈ range (ℓ + 1), ∑ k ∈ range (m + 1), f m k) =
      ∑ s ∈ range (ℓ + 1), ∑ k ∈ range (ℓ + 1 - s), f (s + k) k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 - p.2, p.2⟩) (fun p hp => ?_)
    (fun p hp q hq h => ?_) (fun q hq => ⟨⟨q.1 + q.2, q.2⟩, ?_, ?_⟩) (fun p hp => ?_)
  · simp only [mem_sigma, mem_range] at hp ⊢
    omega
  · simp only [mem_sigma, mem_range] at hp hq
    have h1 := congrArg Sigma.fst h
    have h2 := congrArg Sigma.snd h
    dsimp only at h1 h2
    exact Sigma.ext (by omega) (by simp [h2])
  · simp only [mem_sigma, mem_range] at hq ⊢
    omega
  · exact Sigma.ext (Nat.add_sub_cancel q.1 q.2) (by simp)
  · simp only [mem_sigma, mem_range] at hp
    rw [Nat.sub_add_cancel (by omega)]

private theorem sum_choose_mul_abp_shift (ℓ s n : ℕ) (hs : s ≤ ℓ) (y : ℂ) :
    ∑ k ∈ range (ℓ + 1 - s),
        ((n + k).choose k : ℂ) * alternatingBinomialPowerSum ℓ (s + k) 1 (y + n + 1) =
      alternatingBinomialPowerSum ℓ s 1 y := by
  have hstep (r : ℕ) (z : ℂ) :
      alternatingBinomialPowerSum ℓ r 1 (z + 1) =
        alternatingBinomialPowerSum ℓ r 1 z - alternatingBinomialPowerSum ℓ (r + 1) 1 z := by
    have h := (alternatingBinomialPowerSum_recurrences 1 z ℓ r).1
    rw [add_comm (1 : ℂ) z] at h
    linear_combination h
  have hlast (z : ℂ) : alternatingBinomialPowerSum ℓ (ℓ + 1) 1 z = 0 :=
    (alternatingBinomialPowerSum_eq_sum_stirlingSecond 1 z ℓ (ℓ + 1)).2.1 (Nat.lt_succ_self ℓ)
  induction n with
  | zero =>
    have htele :
        (∑ k ∈ range (ℓ + 1 - s),
            ((0 + k).choose k : ℂ) * alternatingBinomialPowerSum ℓ (s + k) 1 (y + 0 + 1)) =
          ∑ k ∈ range (ℓ + 1 - s),
            (alternatingBinomialPowerSum ℓ (s + k) 1 y -
              alternatingBinomialPowerSum ℓ (s + (k + 1)) 1 y) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, add_zero, hstep (s + k) y,
        Nat.add_assoc]
    simp only [Nat.cast_zero]
    rw [htele, sum_range_sub' (fun k => alternatingBinomialPowerSum ℓ (s + k) 1 y) (ℓ + 1 - s)]
    rw [add_zero, show s + (ℓ + 1 - s) = ℓ + 1 by omega, hlast, sub_zero]
  | succ n ih =>
    have hrewrite :
        (∑ k ∈ range (ℓ + 1 - s),
            ((n + 1 + k).choose k : ℂ) *
              alternatingBinomialPowerSum ℓ (s + k) 1 (y + ↑(n + 1) + 1)) =
          (∑ k ∈ range (ℓ + 1 - s),
              ((n + 1 + k).choose k : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k) 1 (y + n + 1)) -
            ∑ k ∈ range (ℓ + 1 - s),
              ((n + 1 + k).choose k : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k + 1) 1 (y + n + 1) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [show y + ↑(n + 1) + 1 = (y + (n : ℂ) + 1) + 1 by push_cast; ring,
        hstep (s + k) (y + n + 1), mul_sub]
    rw [hrewrite]
    have hfirst :
        (∑ k ∈ range (ℓ + 1 - s),
            ((n + 1 + k).choose k : ℂ) *
              alternatingBinomialPowerSum ℓ (s + k) 1 (y + n + 1)) =
          alternatingBinomialPowerSum ℓ s 1 (y + n + 1) +
            ∑ k ∈ range (ℓ - s),
              ((n + 1 + (k + 1)).choose (k + 1) : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k + 1) 1 (y + n + 1) := by
      rw [show ℓ + 1 - s = (ℓ - s) + 1 by omega, sum_range_succ']
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [add_comm]
      rfl
    have hsecond :
        (∑ k ∈ range (ℓ + 1 - s),
            ((n + 1 + k).choose k : ℂ) *
              alternatingBinomialPowerSum ℓ (s + k + 1) 1 (y + n + 1)) =
          ∑ k ∈ range (ℓ - s),
            ((n + 1 + k).choose k : ℂ) *
              alternatingBinomialPowerSum ℓ (s + k + 1) 1 (y + n + 1) := by
      rw [show ℓ + 1 - s = (ℓ - s) + 1 by omega, sum_range_succ,
        show s + (ℓ - s) + 1 = ℓ + 1 by omega, hlast, mul_zero, add_zero]
    rw [hfirst, hsecond, add_sub_assoc, ← sum_sub_distrib]
    have hdiff :
        (∑ k ∈ range (ℓ - s),
            (((n + 1 + (k + 1)).choose (k + 1) : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k + 1) 1 (y + n + 1) -
              ((n + 1 + k).choose k : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k + 1) 1 (y + n + 1))) =
          ∑ k ∈ range (ℓ - s),
            ((n + (k + 1)).choose (k + 1) : ℂ) *
              alternatingBinomialPowerSum ℓ (s + (k + 1)) 1 (y + n + 1) := by
      refine sum_congr rfl fun k _ => ?_
      have hpas : (n + 1 + (k + 1)).choose (k + 1) =
          (n + (k + 1)).choose (k + 1) + (n + 1 + k).choose k := by
        rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega,
          show n + (k + 1) = n + k + 1 by omega,
          show n + 1 + k = n + k + 1 by omega,
          Nat.choose_succ_succ, add_comm]
      rw [hpas, Nat.cast_add, add_mul, add_sub_cancel_right, show s + k + 1 = s + (k + 1) by omega]
    rw [hdiff, ← ih, show ℓ + 1 - s = (ℓ - s) + 1 by omega, sum_range_succ']
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_comm]

/-- **Power-weighted sums of Fibonacci numbers.** Let $F_k$ denote the Fibonacci numbers and let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum. Then for all natural numbers $\ell$ and $n$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell F_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, F_{n+2(m+1)} -
\sum_{m=0}^{\ell} p_{\ell,m}(1, 1)\, F_{2(m+1)}.$$

The paper's conjecture on the constant term, stated after this theorem, is not included.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 10, Equation (4.7) (`integers-2024-A70-thm-10`). -/
public theorem sum_pow_mul_fib_eq (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * Nat.fib k =
      ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 (n + 1) * Nat.fib (n + 2 * (m + 1)) -
        ∑ m ∈ range (ℓ + 1), alternatingBinomialPowerSum ℓ m 1 1 * Nat.fib (2 * (m + 1)) := by
  cases n with
  | zero =>
    simp [Nat.fib_zero]
  | succ n =>
    rw [(sum_pow_mul_eq (fun k => (Nat.fib k : ℂ)) ℓ (n + 1)).1]
    have hhf (m : ℕ) :
        hypersequence (fun k => (Nat.fib k : ℂ)) (m + 1) (n + 1) =
          (Nat.fib (n + 1 + 2 * (m + 1)) : ℂ) -
            ∑ k ∈ range (m + 1),
              ((n + k).choose k : ℂ) * (Nat.fib (2 * (m + 1 - k)) : ℂ) := by
      rw [hypersequence_natCast, ← hyperFibonacci_eq_hypersequence_aux]
      have h := congrArg (Int.cast (R := ℂ)) (hyperFibonacci_eq_fib_sub_sum (m + 1) (n + 1))
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Nat.cast_sum, Nat.cast_mul] at h
      rw [h]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [show n + 1 + k - 1 = n + k by omega]
    simp_rw [hhf, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_triangle_sub ℓ (fun m k => alternatingBinomialPowerSum ℓ m 1 (↑(n + 1) + 1) *
      (((n + k).choose k : ℂ) * (Nat.fib (2 * (m + 1 - k)) : ℂ)))]
    refine sum_congr rfl fun s hs => ?_
    have hsℓ : s ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hpull :
        (∑ k ∈ range (ℓ + 1 - s),
            alternatingBinomialPowerSum ℓ (s + k) 1 (↑(n + 1) + 1) *
              (((n + k).choose k : ℂ) * (Nat.fib (2 * (s + k + 1 - k)) : ℂ))) =
          (∑ k ∈ range (ℓ + 1 - s),
              ((n + k).choose k : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k) 1 (1 + n + 1)) *
            (Nat.fib (2 * (s + 1)) : ℂ) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [show s + k + 1 - k = s + 1 by omega,
        show (↑(n + 1) : ℂ) + 1 = 1 + (n : ℂ) + 1 by push_cast; ring]
      ring
    rw [hpull, sum_choose_mul_abp_shift ℓ s n hsℓ 1]

/-- **Power-weighted sums of Lucas numbers.** Let $L_k$ denote the Lucas numbers, so $L_0 = 2$,
$L_1 = 1$ and $L_{k+2} = L_{k+1} + L_k$, and let
$p_{\ell,m}(x, y) = \sum_{i=0}^{m} (-1)^i \binom{m}{i} (ix + y)^\ell$ be the alternating binomial
power sum. Then for all natural numbers $\ell$ and $n$, with the convention $0^0 = 1$,
$$\sum_{k=0}^{n} k^\ell L_k = \sum_{m=0}^{\ell} p_{\ell,m}(1, n + 1)\, L_{n+2(m+1)} -
\sum_{m=0}^{\ell} p_{\ell,m}(1, 1)\, L_{2(m+1)} + L_0 \cdot 0^\ell.$$

The paper's conjecture on the constant term, stated after this theorem, is not included.

Source: Daniele Parisse, *On Hypersequences of an Arbitrary Sequence and Their Weighted Sums*,
INTEGERS 24 (2024), Article A70, Theorem 11, Equation (4.9) (`integers-2024-A70-thm-11`). -/
public theorem sum_pow_mul_lucas_eq (ℓ n : ℕ) :
    ∑ k ∈ range (n + 1), (k : ℂ) ^ ℓ * lucasNumber k =
      ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 (n + 1) * lucasNumber (n + 2 * (m + 1)) -
        ∑ m ∈ range (ℓ + 1),
          alternatingBinomialPowerSum ℓ m 1 1 * lucasNumber (2 * (m + 1)) +
        lucasNumber 0 * 0 ^ ℓ := by
  have hgen (t : ℕ) :
      ∑ k ∈ range (t + 1), (k : ℂ) ^ ℓ * lucasNumber k =
        ∑ m ∈ range (ℓ + 1),
            alternatingBinomialPowerSum ℓ m 1 (t + 1) * lucasNumber (t + 2 * (m + 1)) -
          ∑ s ∈ range (ℓ + 1),
            alternatingBinomialPowerSum ℓ s 1 0 * lucasNumber (2 * (s + 1) - 1) := by
    rw [(sum_pow_mul_eq (fun k => (lucasNumber k : ℂ)) ℓ t).1]
    have hhl (m : ℕ) :
        hypersequence (fun k => (lucasNumber k : ℂ)) (m + 1) t =
          (lucasNumber (t + 2 * (m + 1)) : ℂ) -
            ∑ k ∈ range (m + 1),
              ((t + k).choose k : ℂ) * (lucasNumber (2 * (m + 1 - k) - 1) : ℂ) := by
      rw [hypersequence_natCast]
      have h := congrArg (Int.cast (R := ℂ)) (hyperLucas_eq_lucas_sub_sum (m + 1) t)
      simpa only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Nat.cast_sum, Nat.cast_mul] using h
    simp_rw [hhl, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    rw [sum_triangle_sub ℓ (fun m k => alternatingBinomialPowerSum ℓ m 1 (t + 1) *
      (((t + k).choose k : ℂ) * (lucasNumber (2 * (m + 1 - k) - 1) : ℂ)))]
    refine sum_congr rfl fun s hs => ?_
    have hsℓ : s ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hpull :
        (∑ k ∈ range (ℓ + 1 - s),
            alternatingBinomialPowerSum ℓ (s + k) 1 (t + 1) *
              (((t + k).choose k : ℂ) * (lucasNumber (2 * (s + k + 1 - k) - 1) : ℂ))) =
          (∑ k ∈ range (ℓ + 1 - s),
              ((t + k).choose k : ℂ) *
                alternatingBinomialPowerSum ℓ (s + k) 1 (0 + t + 1)) *
            (lucasNumber (2 * (s + 1) - 1) : ℂ) := by
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [show s + k + 1 - k = s + 1 by omega, zero_add]
      ring
    rw [hpull, sum_choose_mul_abp_shift ℓ s t hsℓ 0]
  have h0 := hgen 0
  simp only [sum_range_one, Nat.cast_zero, zero_add] at h0
  rw [hgen n]
  linear_combination -h0

end

end MetaMathlibExt
