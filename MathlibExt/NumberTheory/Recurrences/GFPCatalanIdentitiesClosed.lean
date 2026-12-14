/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Data.Nat.Choose.AlternatingRowSums
public import MathlibExt.Data.Nat.Choose.AlternatingShiftedSum
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
public import MathlibExt.NumberTheory.Recurrences.EvenBinomialAlternatingSum
public import MathlibExt.NumberTheory.Recurrences.FloorPowBinomialSum
public import MathlibExt.NumberTheory.Recurrences.GFPFibSumChoose
public import MathlibExt.NumberTheory.Recurrences.GFPLucasCatalan
public import MathlibExt.NumberTheory.Recurrences.OddBinomialAlternatingSum
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Catalan identities for generalized Fibonacci polynomials

Proves all eight remaining statements from Maribel Diaz Noguera, Rigoberto Flórez,
José L. Ramírez, and Martha Romero Rojas, *Catalan Identities for Generalized Fibonacci
Polynomials*, The Fibonacci Quarterly 62 (2024), Article florez11012023.
-/

namespace MetaMathlibExt

open Polynomial Finset
open scoped QuadraticAlgebra

namespace gfpCatalanIdentitiesClosed

/-! ### Lucas-type explicit formula helpers -/

private theorem lucas_succ_eq {α p₀ : ℤ} (hα : α * p₀ = 2) {p₁ d : ℤ[X]}
    (hd : d = C α * p₁) (g : ℤ[X]) (m : ℕ) :
    C α * generalizedFibonacciPolynomial (C p₀) p₁ d g (m + 1) =
      generalizedFibonacciPolynomial 0 1 d g (m + 2) +
        g * generalizedFibonacciPolynomial 0 1 d g m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [hd]
  | one =>
    simp only [Nat.zero_add, generalizedFibonacciPolynomial_add_two,
      generalizedFibonacciPolynomial_one, generalizedFibonacciPolynomial_zero,
      mul_one, mul_zero, add_zero, mul_add]
    have h1 : C α * (d * p₁) = d ^ 2 := by
      rw [mul_left_comm, ← hd, sq]
    have h2 : C α * (g * C p₀) = 2 * g := by
      rw [mul_left_comm, ← map_mul, hα, map_ofNat, mul_comm]
    rw [h1, h2]
    ring
  | more m ih₀ ih₁ =>
    rw [show m + 2 + 1 = m + 1 + 2 by omega, generalizedFibonacciPolynomial_add_two (C p₀),
      mul_add, mul_left_comm (C α) d, ih₁, mul_left_comm (C α) g, ih₀,
      generalizedFibonacciPolynomial_add_two 0 1 d g (m + 2),
      generalizedFibonacciPolynomial_add_two 0 1 d g m]
    ring

private def lucasChoose (n i : ℕ) : ℕ :=
  (n - i).choose i + if i = 0 then 0 else (n - i - 1).choose (i - 1)

private theorem lucasChoose_eq_div {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n / 2) :
    n * (n - i).choose i / (n - i) = lucasChoose n i := by
  have hmul : n * (n - i).choose i = (n - i) * lucasChoose n i := by
    cases i with
    | zero => simp [lucasChoose]
    | succ j =>
      have h := Nat.add_one_mul_choose_eq (n - (j + 1) - 1) j
      rw [show n - (j + 1) - 1 + 1 = n - (j + 1) by omega] at h
      simp only [lucasChoose, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      rw [mul_add, h, mul_comm ((n - (j + 1)).choose (j + 1)) (j + 1), ← add_mul,
        show n - (j + 1) + (j + 1) = n by omega]
  rw [hmul, Nat.mul_div_cancel_left _ (by omega)]

/-! ### Imaginary part of powers in a quadratic algebra -/

private theorem im_pow_eq_sum {R : Type*} [CommRing R] (d D : R) (n : ℕ) :
    ((ω + algebraMap R (QuadraticAlgebra R D 0) d) ^ n).im =
      ∑ i ∈ range ((n - 1) / 2 + 1),
        (n.choose (2 * i + 1) : R) * d ^ (n - 2 * i - 1) * D ^ i := by
  cases n with
  | zero => simp
  | succ m =>
    let ι := algebraMap R (QuadraticAlgebra R D 0)
    have even_pow (i : ℕ) : (ω : QuadraticAlgebra R D 0) ^ (2 * i) = ι (D ^ i) := by
      rw [pow_mul, map_pow]
      congr 1
      simp [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, ι]
    rw [add_pow, ← QuadraticAlgebra.imₗ_apply, map_sum]
    symm
    have hinj : Set.InjOn (fun i : ℕ => 2 * i + 1) (range (m / 2 + 1)) := by
      intro a _ b _ hab
      dsimp only at hab
      omega
    rw [Nat.succ_sub_one]
    refine sum_of_injOn (fun i => 2 * i + 1) hinj ?_ ?_ ?_
    · intro i hi
      simp only [SetLike.mem_coe, mem_range] at hi ⊢
      omega
    · intro k hk h
      obtain ⟨i, rfl | rfl⟩ := k.even_or_odd'
      · simp [even_pow, ι, ← map_pow]
      · exact (h ⟨i, mem_coe.mpr (mem_range.mpr (by have := mem_range.mp hk; omega)), rfl⟩).elim
    · intro i _
      simp [pow_succ ω (2 * i), even_pow, ι, ← map_pow,
        show m + 1 - (2 * i + 1) = m - 2 * i by omega,
        show m + 1 - 2 * i - 1 = m - 2 * i by omega]
      ring

/-! ### Forward difference helpers for section binomial sums -/

private theorem fwdDiff_iter_zero (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (0 : ℕ → ℤ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext m
    simp [fwdDiff]

private theorem alternating_sum_choose_zero {ℓ n s : ℕ} (hs : s < ℓ) (hℓn : ℓ ≤ n) :
    ∑ i ∈ range (ℓ + 1), (ℓ.choose i : ℤ) * (-1) ^ i * ((n - i).choose s : ℤ) = 0 := by
  have hdiff : (fwdDiff (1 : ℕ))^[ℓ] (fun m => (m.choose s : ℤ)) = 0 := by
    have hsplit : ℓ = (ℓ - s - 1) + (1 + s) := by omega
    have hc := fwdDiff_iter_choose (R := ℤ) 0 s
    simp only [Nat.add_zero] at hc
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hc]
    have h1 : fwdDiff (1 : ℕ) (fun m : ℕ => (m.choose 0 : ℤ)) = 0 := by
      funext m
      simp [fwdDiff]
    rw [Function.iterate_one, h1, fwdDiff_iter_zero]
  have h := congrFun hdiff (n - ℓ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  rw [← sum_range_reflect]
  refine (sum_congr rfl fun i hi => ?_).trans h
  have hiℓ : i ≤ ℓ := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.choose_symm hiℓ, smul_eq_mul, mul_one]
  rw [show n - (ℓ - i) = n - ℓ + i by omega, mul_comm (ℓ.choose i : ℤ)]

private theorem sectionBinomialSum_recurrence {R : Type*} [CommRing R] (t : R) {ℓ s : ℕ}
    (hs : s < ℓ) {n : ℕ} (hℓn : ℓ ≤ n) :
    ∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
        (∑ j ∈ range (n - i + 1), ((n - i).choose (ℓ * j + s) : R) * t ^ j) -
      t * (∑ j ∈ range (n - ℓ + 1), ((n - ℓ).choose (ℓ * j + s) : R) * t ^ j) = 0 := by
  have hℓ : 1 ≤ ℓ := by omega
  have hext (i : ℕ) (hi : i ≤ ℓ) :
      ∑ j ∈ range (n - i + 1), ((n - i).choose (ℓ * j + s) : R) * t ^ j =
        ∑ j ∈ range (n + 1), ((n - i).choose (ℓ * j + s) : R) * t ^ j := by
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    have hj' : n - i < j := by simpa [mem_range] using hj
    have hlt : n - i < ℓ * j + s := by
      have : j ≤ ℓ * j := Nat.le_mul_of_pos_left j hℓ
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  have hsum :
      ∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i *
          (∑ j ∈ range (n - i + 1), ((n - i).choose (ℓ * j + s) : R) * t ^ j) =
        ∑ j ∈ range (n + 1), t ^ j *
          ∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i * ((n - i).choose (ℓ * j + s) : R) := by
    calc
      _ = ∑ i ∈ range (ℓ + 1), ∑ j ∈ range (n + 1),
            ((ℓ.choose i : R) * (-1) ^ i * ((n - i).choose (ℓ * j + s) : R)) * t ^ j := by
        refine sum_congr rfl fun i hi => ?_
        rw [hext i (Nat.le_of_lt_succ (mem_range.mp hi)), mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  rw [hsum, sum_range_succ']
  have hzero :
      ∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i * ((n - i).choose (ℓ * 0 + s) : R) = 0 := by
    simpa only [Nat.mul_zero, Nat.zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, Int.cast_zero] using
      congrArg (fun z : ℤ => (z : R)) (alternating_sum_choose_zero hs hℓn)
  rw [hzero, mul_zero, add_zero]
  have hpos (j : ℕ) :
      ∑ i ∈ range (ℓ + 1), (ℓ.choose i : R) * (-1) ^ i * ((n - i).choose (ℓ * (j + 1) + s) : R) =
        ((n - ℓ).choose (ℓ * j + s) : R) := by
    by_cases hjn : ℓ * (j + 1) + s ≤ n
    · have hz := alternating_sum_choose_mul_choose_sub hℓ hℓn (by omega : 1 ≤ j + 1) hjn
      simpa only [Nat.add_sub_cancel, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast] using congrArg (fun z : ℤ => (z : R)) hz
    · have h1 : ∀ i ∈ range (ℓ + 1), ((n - i).choose (ℓ * (j + 1) + s) : R) = 0 := fun i _ => by
        simp [Nat.choose_eq_zero_of_lt (by omega : n - i < ℓ * (j + 1) + s)]
      have h2 : n - ℓ < ℓ * j + s := by
        rw [Nat.mul_add_one] at hjn
        omega
      rw [sum_eq_zero fun i hi => by rw [h1 i hi, mul_zero], Nat.choose_eq_zero_of_lt h2,
        Nat.cast_zero]
  simp_rw [hpos]
  apply sub_eq_zero.mpr
  have halign :
      ∑ j ∈ range n, t ^ (j + 1) * ((n - ℓ).choose (ℓ * j + s) : R) =
        ∑ j ∈ range (n - ℓ + 1), t ^ (j + 1) * ((n - ℓ).choose (ℓ * j + s) : R) := by
    symm
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    have hj' : n - ℓ < j := by simpa [mem_range] using hj
    have hlt : n - ℓ < ℓ * j + s := by
      have : j ≤ ℓ * j := Nat.le_mul_of_pos_left j hℓ
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [halign, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ']
  ring

/-! ### Integral and two-sided recurrence helpers -/

private theorem gfp_fib_one_one (n : ℕ) :
    generalizedFibonacciPolynomial 0 1 1 1 n = (Nat.fib n : ℤ[X]) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
    rw [generalizedFibonacciPolynomial_add_two, ih₁, ih₀, Nat.fib_add_two]
    push_cast
    ring

private theorem unique_twoSided_rec {u v : ℝ} (hv : v ≠ 0) {F G : ℤ → ℝ}
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hFrec : ∀ m : ℤ, F (m + 2) = u * F (m + 1) + v * F m)
    (hG0 : G 0 = 0) (hG1 : G 1 = 1) (hGrec : ∀ m : ℤ, G (m + 2) = u * G (m + 1) + v * G m)
    (m : ℤ) : F m = G m := by
  have hnat (k : ℕ) : F k = G k := by
    induction k using Nat.twoStepInduction with
    | zero => simpa using hF0.trans hG0.symm
    | one => simpa using hF1.trans hG1.symm
    | more k ih₀ ih₁ =>
      have h1 := hFrec k
      have h2 := hGrec k
      push_cast
      rw [h1, h2, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, ih₁, ih₀]
  have hneg (k : ℕ) : F (-(k : ℤ)) = G (-(k : ℤ)) := by
    induction k using Nat.twoStepInduction with
    | zero => simpa using hnat 0
    | one =>
      have h1 := hFrec (-1)
      have h2 := hGrec (-1)
      norm_num [hF0, hF1, hG0, hG1] at h1 h2
      apply mul_left_cancel₀ hv
      linear_combination h2 - h1
    | more k ih₀ ih₁ =>
      have h1 := hFrec (-((k + 2 : ℕ) : ℤ))
      have h2 := hGrec (-((k + 2 : ℕ) : ℤ))
      have hp1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hp2 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by push_cast; ring
      rw [hp1, hp2] at h1 h2
      apply mul_left_cancel₀ hv
      linear_combination h2 - h1 - u * ih₁ + ih₀
  cases m with
  | ofNat k => exact hnat k
  | negSucc k =>
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega]
    exact hneg (k + 1)

private theorem sum_choose_mul_idx (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (i : ℝ) * a ^ i * b ^ (n - i) =
      (n : ℝ) * a * (a + b) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero,
    add_pow, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hch : ((m + 1).choose (i + 1) : ℝ) * (i + 1 : ℝ) = (m + 1 : ℝ) * (m.choose i : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m i).symm
  rw [Nat.add_sub_add_right, pow_succ a i]
  push_cast
  linear_combination (a * a ^ i * b ^ (m - i)) * hch

private theorem sum_choose_mul_sub_two_mul (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * a ^ i * b ^ (n - i) * ((n : ℝ) - 2 * i) =
      (n : ℝ) * (b - a) * (a + b) ^ (n - 1) := by
  have hsplit :
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * a ^ i * b ^ (n - i) * ((n : ℝ) - 2 * i) =
        (∑ i ∈ range (n + 1), (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) * a ^ i * b ^ (n - i)) -
          ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (i : ℝ) * a ^ i * b ^ (n - i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  have href :
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) * a ^ i * b ^ (n - i) =
        (n : ℝ) * b * (b + a) ^ (n - 1) := by
    rw [← sum_choose_mul_idx b a hn, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [Nat.add_sub_cancel, Nat.choose_symm hin, Nat.sub_sub_self hin]
    ring
  rw [hsplit, href, sum_choose_mul_idx a b hn, add_comm b a]
  ring

end gfpCatalanIdentitiesClosed

open gfpCatalanIdentitiesClosed

@[expose] public section

/-- **Explicit formula for Lucas-type generalized Fibonacci polynomials.** Let $\alpha$ and $p_0$
be integers with $\alpha p_0 = 2$, let $p_1$ and $g$ be polynomials with integer coefficients, and
put $d = \alpha p_1$. Let $L_n$ be the generalized Fibonacci polynomials defined by $L_0 = p_0$,
$L_1 = p_1$ and $L_{n+2} = d L_{n+1} + g L_n$. Then for every $n \ge 1$, writing
$c_i = \lfloor n \binom{n-i}{i} / (n-i) \rfloor$,
$$\alpha L_n = \sum_{i=0}^{\lfloor n/2 \rfloor} c_i \, d^{n-2i} g^i.$$

The quotient $n \binom{n-i}{i} / (n-i)$ is always an integer, so the floor does not change it;
the source writes the coefficient as $\frac{n}{n-i} \binom{n-i}{i}$ and quotes the formula from
Flórez and Saunders.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Lemma 3.1 (2) (`fq-2024-florez11012023-lem-3.1`). -/
public theorem gfp_lucas_eq_sum_choose {α p₀ : ℤ} (hα : α * p₀ = 2) {p₁ d : ℤ[X]}
    (hd : d = C α * p₁) (g : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    C α * generalizedFibonacciPolynomial (C p₀) p₁ d g n =
      ∑ i ∈ range (n / 2 + 1),
        ((n * (n - i).choose i / (n - i) : ℕ) : ℤ[X]) * d ^ (n - 2 * i) * g ^ i := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [hd]
  · have hn2 : 2 ≤ n := by omega
    have h := lucas_succ_eq hα hd g (n - 1)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
      gfp_fib_eq_sum_choose d g (show 1 ≤ n + 1 by omega),
      gfp_fib_eq_sum_choose d g (show 1 ≤ n - 1 by omega),
      Nat.add_sub_cancel, show (n - 1 - 1) / 2 + 1 = n / 2 by omega] at h
    rw [h]
    have hrhs :
        ∑ i ∈ range (n / 2 + 1),
            ((n * (n - i).choose i / (n - i) : ℕ) : ℤ[X]) * d ^ (n - 2 * i) * g ^ i =
          ∑ i ∈ range (n / 2 + 1), (lucasChoose n i : ℤ[X]) * d ^ (n - 2 * i) * g ^ i := by
      refine sum_congr rfl fun i hi => ?_
      rw [lucasChoose_eq_div hn (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [hrhs, sum_range_succ', sum_range_succ' (fun i => (lucasChoose n i : ℤ[X]) * _ * _),
      mul_sum, add_right_comm, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [lucasChoose, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, Nat.cast_add,
      show n + 1 - (i + 1) - 1 = n - (i + 1) by omega,
      show n + 1 - 2 * (i + 1) - 1 = n - 2 * (i + 1) by omega,
      show n - 1 - i - 1 = n - (i + 1) - 1 by omega,
      show n - 1 - 2 * i - 1 = n - 2 * (i + 1) by omega, pow_succ g]
    ring

/-- **Catalan identity for Fibonacci-type generalized Fibonacci polynomials.** Let $d$ and $g$ be
polynomials with integer coefficients, and let $F_n$ be the generalized Fibonacci polynomials
defined by $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = d F_{n+1} + g F_n$. Then for every natural number
$n$ (for $n = 0$ both sides are $0$),
$$2^{n-1} F_n = \sum_{i=0}^{\lfloor (n-1)/2 \rfloor} \binom{n}{2i+1} d^{n-2i-1} (4g + d^2)^i.$$

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Theorem 3.3 (1) (`fq-2024-florez11012023-thm-3.3`). -/
public theorem gfp_fib_catalan (d g : ℤ[X]) (n : ℕ) :
    2 ^ (n - 1) * generalizedFibonacciPolynomial 0 1 d g n =
      ∑ i ∈ range ((n - 1) / 2 + 1),
        (n.choose (2 * i + 1) : ℤ[X]) * d ^ (n - 2 * i - 1) * (4 * g + d ^ 2) ^ i := by
  let D := 4 * g + d ^ 2
  let z := ω + algebraMap ℤ[X] (QuadraticAlgebra ℤ[X] D 0) d
  rw [← im_pow_eq_sum]
  have h2 : (2 : ℤ[X]) ≠ 0 := by
    rw [show (2 : ℤ[X]) = C (2 : ℤ) by simp, ne_eq, C_eq_zero]
    decide
  have hpow (m : ℕ) : 2 ^ m * generalizedFibonacciPolynomial 0 1 d g m = 2 * (z ^ m).im := by
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp [z]
    | more m ih₀ ih₁ =>
      let F := generalizedFibonacciPolynomial 0 1 d g
      calc
        _ = 2 * d * (2 ^ (m + 1) * F (m + 1)) + 4 * g * (2 ^ m * F m) := by
          rw [generalizedFibonacciPolynomial_add_two]
          dsimp only [F]
          ring
        _ = 2 * (z ^ (m + 2)).im := by
          rw [ih₀, ih₁]
          have hz : z.re = d := by simp [z]
          have hz' : z.im = 1 := by simp [z]
          simp only [pow_succ, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hz, hz', D]
          ring
  cases n with
  | zero => simp
  | succ m =>
    apply mul_left_cancel₀ h2
    rw [← mul_assoc, ← pow_succ', Nat.succ_sub_one]
    exact hpow (m + 1)

/-- **Webb–Parberry binomial identity.** For natural numbers $m < n$,
$$\binom{n-m-1}{m} = 2^{2m-n+1} \sum_{j=m}^{\lfloor (n-1)/2 \rfloor} \binom{j}{m} \binom{n}{2j+1},$$
an identity of rational numbers in which the exponent $2m-n+1$ may be negative.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Lemma 3.2 (1) (`fq-2024-florez11012023-lem-3.2`). -/
public theorem choose_sub_sub_one_eq_two_zpow_mul_sum {m n : ℕ} (hmn : m < n) :
    ((n - m - 1).choose m : ℚ) =
      (2 : ℚ) ^ (2 * (m : ℤ) - n + 1) *
        ∑ j ∈ Icc m ((n - 1) / 2), (j.choose m : ℚ) * (n.choose (2 * j + 1) : ℚ) := by
  by_cases hm : m ≤ (n - 1) / 2
  · have h2 : (2 : ℤ[X]) ≠ 0 := by
      rw [show (2 : ℤ[X]) = C (2 : ℤ) by simp, ne_eq, C_eq_zero]
      decide
    have hpoly :
        ∑ i ∈ range ((n - 1) / 2 + 1),
            ((n - i - 1).choose i : ℤ[X]) * 2 ^ (n - 2 * i - 1) * X ^ i =
          ∑ j ∈ range ((n - 1) / 2 + 1), (n.choose (2 * j + 1) : ℤ[X]) * (X + 1) ^ j := by
      apply mul_left_cancel₀ (pow_ne_zero (n - 1) h2)
      rw [← gfp_fib_eq_sum_choose 2 X (by omega : 1 ≤ n), gfp_fib_catalan 2 X n, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' : 2 * j ≤ n - 1 := by have := mem_range.mp hj; omega
      rw [show (4 : ℤ[X]) * X + 2 ^ 2 = 2 ^ 2 * (X + 1) by ring, mul_pow, ← pow_mul]
      calc
        _ = (n.choose (2 * j + 1) : ℤ[X]) * (2 ^ (n - 2 * j - 1) * 2 ^ (2 * j)) * (X + 1) ^ j := by
          ring
        _ = _ := by
          rw [← pow_add, show n - 2 * j - 1 + 2 * j = n - 1 by omega]
          ring
    have hz := congrArg (fun p : ℤ[X] => p.coeff m) hpoly
    simp only [finsetSum_coeff] at hz
    have hlhs :
        (∑ i ∈ range ((n - 1) / 2 + 1),
            (((n - i - 1).choose i : ℤ[X]) * 2 ^ (n - 2 * i - 1) * X ^ i).coeff m) =
          ((n - m - 1).choose m : ℤ) * 2 ^ (n - 2 * m - 1) := by
      have hterm (i : ℕ) :
          (((n - i - 1).choose i : ℤ[X]) * 2 ^ (n - 2 * i - 1) * X ^ i).coeff m =
            if m = i then ((n - i - 1).choose i : ℤ) * 2 ^ (n - 2 * i - 1) else 0 := by
        rw [show ((n - i - 1).choose i : ℤ[X]) * 2 ^ (n - 2 * i - 1) =
          C (((n - i - 1).choose i : ℤ) * 2 ^ (n - 2 * i - 1)) by simp, coeff_C_mul_X_pow]
      simp_rw [hterm]
      rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
    have hrhs :
        (∑ j ∈ range ((n - 1) / 2 + 1),
            ((n.choose (2 * j + 1) : ℤ[X]) * (X + 1) ^ j).coeff m) =
          ∑ j ∈ Icc m ((n - 1) / 2), (j.choose m : ℤ) * (n.choose (2 * j + 1) : ℤ) := by
      have hterm (j : ℕ) :
          ((n.choose (2 * j + 1) : ℤ[X]) * (X + 1) ^ j).coeff m =
            (j.choose m : ℤ) * (n.choose (2 * j + 1) : ℤ) := by
        rw [show (n.choose (2 * j + 1) : ℤ[X]) = C (n.choose (2 * j + 1) : ℤ) by simp,
          show (X + 1 : ℤ[X]) = X + C 1 by simp, coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul,
          mul_comm]
      simp_rw [hterm]
      symm
      refine sum_subset (fun j hj => mem_range.mpr (by have := (mem_Icc.mp hj).2; omega)) ?_
      intro j hj hjm
      have hjlt : j < m := by
        have := mem_range.mp hj
        simp only [mem_Icc, not_and_or, not_le] at hjm
        omega
      simp [Nat.choose_eq_zero_of_lt hjlt]
    rw [hlhs, hrhs] at hz
    have hq := congrArg (Int.castRingHom ℚ) hz
    simp only [map_mul, map_sum, map_pow, map_ofNat, Int.coe_castRingHom, Int.cast_natCast] at hq
    have hexp : ((n - 2 * m - 1 : ℕ) : ℤ) = (n : ℤ) - 2 * m - 1 := by omega
    calc
      ((n - m - 1).choose m : ℚ)
          = (2 : ℚ) ^ (2 * (m : ℤ) - n + 1) *
              (((n - m - 1).choose m : ℚ) * (2 : ℚ) ^ ((n - 2 * m - 1 : ℕ) : ℤ)) := by
        rw [mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hexp,
          show 2 * (m : ℤ) - n + 1 + ((n : ℤ) - 2 * m - 1) = 0 by ring, zpow_zero, mul_one]
      _ = _ := by rw [zpow_natCast, hq]
  · have hlt : n - m - 1 < m := by omega
    have hemp : Icc m ((n - 1) / 2) = ∅ := Icc_eq_empty (by omega)
    simp [Nat.choose_eq_zero_of_lt hlt, hemp]

/-- **Generating function of the binomial section sums.** Let $R$ be a commutative ring, $t \in R$,
and let $\ell$ and $s$ be natural numbers with $s < \ell$. Put
$T_{\ell,s}(n; t) = \sum_{i=0}^{n} \binom{n}{\ell i + s} t^i$. Then, as formal power series in $x$
over $R$,
$$\Big( \sum_{n \ge 0} T_{\ell,s}(n; t) x^n \Big) \big( (1-x)^\ell - t x^\ell \big) =
\sum_{k=0}^{\ell-1} \Big( \sum_{i=0}^{k} (-1)^i \binom{\ell}{i} \sum_{r=0}^{k} \binom{k-i}{r\ell+s}
t^r \Big) x^k.$$
That is, the generating function of $T_{\ell,s}(n; t)$ is this polynomial divided by
$(1-x)^\ell - t x^\ell$.

The printed numerator in the source has $t^t$, a typo for $t^r$ ($r$ is the summation index), and
the range $s < \ell$ is the one of (4.4). For $s \ge \ell$ the identity fails: for $\ell = 1$,
$s = 1$, $t = 2$ the left side is $x/(1-x)$ and the right side is $0$.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Theorem 4.5 (`fq-2024-florez11012023-thm-4.5`). -/
public theorem sectionBinomialSum_generatingFunction {R : Type*} [CommRing R] (t : R)
    {ℓ s : ℕ} (hs : s < ℓ) :
    PowerSeries.mk (fun n => ∑ i ∈ range (n + 1), (n.choose (ℓ * i + s) : R) * t ^ i) *
        ((1 - PowerSeries.X) ^ ℓ - PowerSeries.C t * PowerSeries.X ^ ℓ) =
      ∑ k ∈ range ℓ, PowerSeries.C (∑ i ∈ range (k + 1), (-1 : R) ^ i * (ℓ.choose i : R) *
        ∑ r ∈ range (k + 1), ((k - i).choose (r * ℓ + s) : R) * t ^ r) * PowerSeries.X ^ k := by
  have hℓ : 1 ≤ ℓ := by omega
  let T (n : ℕ) : R := ∑ i ∈ range (n + 1), (n.choose (ℓ * i + s) : R) * t ^ i
  let F := PowerSeries.mk T
  let a (i : ℕ) : R := (ℓ.choose i : R) * (-1) ^ i
  let b (k : ℕ) : R := ∑ i ∈ range (k + 1), (-1 : R) ^ i * (ℓ.choose i : R) *
    ∑ r ∈ range (k + 1), ((k - i).choose (r * ℓ + s) : R) * t ^ r
  have hpow : (1 - PowerSeries.X : PowerSeries R) ^ ℓ =
      ∑ i ∈ range (ℓ + 1), PowerSeries.C (a i) * PowerSeries.X ^ i := by
    rw [sub_eq_add_neg, add_comm, show -(PowerSeries.X : PowerSeries R) =
      PowerSeries.C (-1 : R) * PowerSeries.X by simp, add_pow]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_pow, one_pow, mul_one, a, map_mul, map_pow, map_neg, map_one, map_natCast]
    ac_rfl
  have hcoeff (n i : ℕ) (c : R) :
      PowerSeries.coeff n (F * (PowerSeries.C c * PowerSeries.X ^ i)) =
        if i ≤ n then c * T (n - i) else 0 := by
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
    simp [F, mul_comm]
  change F * ((1 - PowerSeries.X) ^ ℓ - PowerSeries.C t * PowerSeries.X ^ ℓ) =
    ∑ k ∈ range ℓ, PowerSeries.C (b k) * PowerSeries.X ^ k
  ext n
  rw [hpow, mul_sub, mul_sum, map_sub, map_sum, map_sum, hcoeff]
  simp_rw [hcoeff, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n < ℓ
  · rw [ite_eq_right (by omega : ¬ ℓ ≤ n), sub_zero]
    have hrhs : (∑ k ∈ range ℓ, if n = k then b k else 0) = b n := by
      rw [sum_eq_single n]
      · simp
      · intro k _ hk
        exact ite_eq_right (Ne.symm hk)
      · exact fun h => (h (mem_range.mpr hn)).elim
    rw [hrhs]
    calc
      (∑ i ∈ range (ℓ + 1), if i ≤ n then a i * T (n - i) else 0)
          = ∑ i ∈ range (n + 1), if i ≤ n then a i * T (n - i) else 0 := by
        symm
        refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
        exact ite_eq_right (by simpa [mem_range, Nat.lt_succ_iff] using hi)
      _ = ∑ i ∈ range (n + 1), a i * T (n - i) :=
        sum_congr rfl fun i hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = b n := by
        refine sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        rw [show a i = (-1 : R) ^ i * (ℓ.choose i : R) by dsimp [a]; ring]
        congr 1
        dsimp only [T]
        have hcomm :
            ∑ r ∈ range (n - i + 1), ((n - i).choose (ℓ * r + s) : R) * t ^ r =
              ∑ r ∈ range (n - i + 1), ((n - i).choose (r * ℓ + s) : R) * t ^ r := by
          refine sum_congr rfl fun r _ => ?_
          rw [Nat.mul_comm]
        rw [hcomm]
        refine sum_subset (range_mono (by omega)) fun r _ hr => ?_
        have hr' : n - i < r := by simpa [mem_range] using hr
        have hlt : n - i < r * ℓ + s := by
          have : r ≤ r * ℓ := Nat.le_mul_of_pos_right r hℓ
          omega
        simp [Nat.choose_eq_zero_of_lt hlt]
  · have hn' : ℓ ≤ n := Nat.le_of_not_gt hn
    rw [ite_eq_left hn']
    have hrhs : (∑ k ∈ range ℓ, if n = k then b k else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      exact ite_eq_right (by have := mem_range.mp hk; omega)
    rw [hrhs]
    have hrec := sectionBinomialSum_recurrence t hs hn'
    change (∑ i ∈ range (ℓ + 1), a i * T (n - i)) - t * T (n - ℓ) = 0 at hrec
    rw [← hrec]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    exact ite_eq_left (by have := mem_range.mp hi; omega)

/-- **Integral representation of Fibonacci-type generalized Fibonacci polynomials.** Let $d$ and
$g$ be polynomials with integer coefficients, and let $F_n$ be the generalized Fibonacci
polynomials defined by $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = d F_{n+1} + g F_n$. If $x$ is a real
number with $d(x)^2 + 4 g(x) \ge 0$, then for every $n \ge 2$,
$$F_n(x) = \frac{n}{2^n} \int_{-1}^{1} \left( d(x) + y \sqrt{d(x)^2 + 4 g(x)} \right)^{n-1} dy.$$

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Proposition 5.1 (`fq-2024-florez11012023-prop-5.1`). -/
public theorem gfp_fib_eval_eq_integral (d g : ℤ[X]) (x : ℝ)
    (hx : 0 ≤ aeval x d ^ 2 + 4 * aeval x g) {n : ℕ} (hn : 2 ≤ n) :
    aeval x (generalizedFibonacciPolynomial 0 1 d g n) =
      n / 2 ^ n * ∫ y in (-1 : ℝ)..1,
        (aeval x d + y * Real.sqrt (aeval x d ^ 2 + 4 * aeval x g)) ^ (n - 1) := by
  set u : ℝ := aeval x d
  set D : ℝ := u ^ 2 + 4 * aeval x g
  set s : ℝ := Real.sqrt D
  have hcat := congrArg (aeval x) (gfp_fib_catalan d g n)
  simp only [map_mul, map_pow, map_ofNat, map_sum, map_add, map_natCast] at hcat
  have hpow2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hD : 4 * aeval x g + u ^ 2 = D := by dsimp [D]; ring
  have hint :
      ∫ y in (-1 : ℝ)..1, (u + y * s) ^ (n - 1) =
        ∑ k ∈ range n,
          ((n - 1).choose k : ℝ) * u ^ (n - 1 - k) * s ^ k *
            ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1)) := by
    have hexp (y : ℝ) :
        (u + y * s) ^ (n - 1) =
          ∑ k ∈ range n, ((n - 1).choose k : ℝ) * u ^ (n - 1 - k) * s ^ k * y ^ k := by
      rw [add_comm u, add_pow, show n - 1 + 1 = n by omega]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow]
  have heven :
      ∑ k ∈ range n, ((n - 1).choose k : ℝ) * u ^ (n - 1 - k) * s ^ k *
          ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1)) =
        ∑ i ∈ range ((n - 1) / 2 + 1),
          ((n - 1).choose (2 * i) : ℝ) * u ^ (n - 2 * i - 1) * D ^ i *
            (2 / (2 * (i : ℝ) + 1)) := by
    symm
    have hinj : Set.InjOn (fun i : ℕ => 2 * i) (range ((n - 1) / 2 + 1)) :=
      (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)).injOn
    refine sum_of_injOn (fun i => 2 * i) hinj ?_ ?_ ?_
    · intro i hi
      simp only [SetLike.mem_coe, mem_range] at hi ⊢
      omega
    · intro k hk hmiss
      obtain ⟨i, rfl | rfl⟩ := k.even_or_odd'
      · exact (hmiss ⟨i, mem_coe.mpr (mem_range.mpr (by have := mem_range.mp hk; omega)), rfl⟩).elim
      · have hsign : (-1 : ℝ) ^ (2 * i + 1 + 1) = 1 := by
          rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, pow_mul]
          norm_num
        simp [hsign]
    · intro i _
      have hsign : (-1 : ℝ) ^ (2 * i + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      have hs : s ^ (2 * i) = D ^ i := by
        rw [pow_mul, Real.sq_sqrt hx]
      rw [hsign, hs, show n - 1 - 2 * i = n - 2 * i - 1 by omega]
      push_cast
      ring
  rw [hint, heven]
  apply mul_left_cancel₀ hpow2
  rw [hcat, hD, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hch : (n : ℝ) * ((n - 1).choose (2 * i) : ℝ) =
      (n.choose (2 * i + 1) : ℝ) * (2 * (i : ℝ) + 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (2 * i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    exact_mod_cast h
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hodd : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [h2n]
  change (n.choose (2 * i + 1) : ℝ) * u ^ (n - 2 * i - 1) * D ^ i = _
  field_simp
  linear_combination -(u ^ (n - 2 * i - 1) * D ^ i) * hch

/-- **Stewart's integral formula for the Fibonacci numbers.** For every integer $n \ge 1$, the
$n$-th Fibonacci number $F_n$ (with $F_0 = 0$ and $F_1 = 1$) satisfies
$$F_n = \frac{n}{2^n} \int_{-1}^{1} \left(1 + y\sqrt{5}\right)^{n-1} dy.$$

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Corollary 5.1 (`fq-2024-florez11012023-cor-5.1`). -/
public theorem fib_eq_integral_one_add_mul_sqrt_five {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℝ) = n / 2 ^ n * ∫ y in (-1 : ℝ)..1, (1 + y * Real.sqrt 5) ^ (n - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    norm_num [intervalIntegral.integral_const]
  · have h := gfp_fib_eval_eq_integral 1 1 0 (by norm_num) (show 2 ≤ n by omega)
    rw [gfp_fib_one_one] at h
    have h5 : (1 : ℝ) + 4 = 5 := by norm_num
    simpa [h5] using h

/-- **Binomial sum of generalized Fibonacci polynomials as an integral.** Let $d$ and $g$ be
polynomials with integer coefficients, let $F_m$ be the generalized Fibonacci polynomials with
$F_0 = 0$, $F_1 = 1$ and $F_{m+2} = d F_{m+1} + g F_m$, and let $x$ be a real number with
$d(x)^2 + 4 g(x) \ge 0$ and $g(x) \ne 0$. Let $\Phi \colon \mathbb{Z} \to \mathbb{R}$ satisfy
$\Phi(m) = F_m(x)$ for $m \ge 0$ and $\Phi(m+2) = d(x) \Phi(m+1) + g(x) \Phi(m)$ for every integer
$m$. Then for every real $k \ge 2$ and every integer $n \ge 1$,
$$\sum_{i=0}^{n} (-1)^{n+1} \binom{n}{i} (k+1)^i (k-1)^{n-i} g(x)^i \, \Phi(n-2i)
  = n \int_{-k}^{k} \Big(y \sqrt{d(x)^2 + 4 g(x)} + d(x)\Big)^{n-1} dy.$$

The extension $\Phi$ of $m \mapsto F_m(x)$ to negative indices exists only when $g(x) \ne 0$: if
$g(x) = 0$, the recurrence at $m = -1$ forces $F_1(x) = d(x) F_0(x) = 0$.

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Proposition 5.2 (`fq-2024-florez11012023-prop-5.2`). -/
public theorem gfp_fib_binomial_sum_eq_integral (d g : ℤ[X]) (x : ℝ)
    (hx : 0 ≤ aeval x d ^ 2 + 4 * aeval x g) (hg : aeval x g ≠ 0) (F : ℤ → ℝ)
    (hF : ∀ m : ℕ, F m = aeval x (generalizedFibonacciPolynomial 0 1 d g m))
    (hrec : ∀ m : ℤ, F (m + 2) = aeval x d * F (m + 1) + aeval x g * F m)
    {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        aeval x g ^ i * F ((n : ℤ) - 2 * i) =
      n * ∫ y in -k..k, (y * Real.sqrt (aeval x d ^ 2 + 4 * aeval x g) + aeval x d) ^ (n - 1) := by
  have _ := hk
  set u : ℝ := aeval x d
  set v : ℝ := aeval x g
  set D : ℝ := u ^ 2 + 4 * v
  set s : ℝ := Real.sqrt D
  have hF0 : F 0 = 0 := by simpa using hF 0
  have hF1 : F 1 = 1 := by simpa using hF 1
  rcases hx.lt_or_eq with hDpos | hDzero
  · have hspos : 0 < s := Real.sqrt_pos.mpr hDpos
    have hsne : s ≠ 0 := hspos.ne'
    have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
    let r₁ : ℝ := (u + s) / 2
    let r₂ : ℝ := (u - s) / 2
    have hr12 : r₁ * r₂ = -v := by
      dsimp [r₁, r₂]
      linear_combination -hs2 / 4
    have hr1ne : r₁ ≠ 0 := fun h => hg (by rw [h, zero_mul] at hr12; linarith)
    have hr2ne : r₂ ≠ 0 := fun h => hg (by rw [h, mul_zero] at hr12; linarith)
    have hr1sq : r₁ ^ 2 = u * r₁ + v := by
      dsimp [r₁]
      linear_combination hs2 / 4
    have hr2sq : r₂ ^ 2 = u * r₂ + v := by
      dsimp [r₂]
      linear_combination hs2 / 4
    have hbinet (m : ℤ) : F m = (r₁ ^ m - r₂ ^ m) / s := by
      refine unique_twoSided_rec hg hF0 hF1 hrec (G := fun t => (r₁ ^ t - r₂ ^ t) / s)
        (by simp) (by dsimp [r₁, r₂]; field_simp; ring) (fun t => ?_) m
      rw [zpow_add₀ hr1ne, zpow_add₀ hr2ne, zpow_add₀ hr1ne, zpow_add₀ hr2ne,
        zpow_two, zpow_two, ← sq, ← sq, zpow_one, zpow_one, hr1sq, hr2sq]
      ring
    have hrhs :
        (n : ℝ) * ∫ y in -k..k, (y * s + u) ^ (n - 1) =
          ((k * s + u) ^ n - (-k * s + u) ^ n) / s := by
      have hcomp :
          ∫ y in -k..k, (y * s + u) ^ (n - 1) =
            s⁻¹ * ∫ z in (s * (-k) + u)..(s * k + u), z ^ (n - 1) := by
        simpa [mul_comm s, smul_eq_mul] using
          (intervalIntegral.integral_comp_mul_add (fun z : ℝ => z ^ (n - 1)) hsne u
            (a := -k) (b := k))
      rw [hcomp, integral_pow, show n - 1 + 1 = n by omega, Nat.cast_sub hn, Nat.cast_one,
        sub_add_cancel]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrhs]
    have hlhs :
        ∑ i ∈ range (n + 1), (-1 : ℝ) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i *
            (k - 1) ^ (n - i) * v ^ i * F ((n : ℤ) - 2 * i) =
          (((-1 : ℝ) ^ (n + 1) * (-(k + 1) * r₂ + (k - 1) * r₁) ^ n) -
            ((-1 : ℝ) ^ (n + 1) * (-(k + 1) * r₁ + (k - 1) * r₂) ^ n)) / s := by
      conv_rhs =>
        rw [add_pow (-(k + 1) * r₂), add_pow (-(k + 1) * r₁), mul_sum, mul_sum,
          sub_div, sum_div, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hv_eq : v = -(r₁ * r₂) := by rw [hr12, neg_neg]
      have hpow1 : r₁ ^ (i : ℤ) * r₁ ^ ((n : ℤ) - 2 * i) = r₁ ^ (n - i) := by
        rw [← zpow_add₀ hr1ne, show (i : ℤ) + ((n : ℤ) - 2 * i) = ((n - i : ℕ) : ℤ) by omega,
          zpow_natCast]
      have hpow2 : r₂ ^ (i : ℤ) * r₂ ^ ((n : ℤ) - 2 * i) = r₂ ^ (n - i) := by
        rw [← zpow_add₀ hr2ne, show (i : ℤ) + ((n : ℤ) - 2 * i) = ((n - i : ℕ) : ℤ) by omega,
          zpow_natCast]
      rw [hbinet, hv_eq, neg_pow (r₁ * r₂), mul_pow r₁ r₂, mul_pow (-(k + 1)) r₂,
        mul_pow (-(k + 1)) r₁, mul_pow (k - 1) r₁, mul_pow (k - 1) r₂]
      have h1 : (-(k + 1) : ℝ) ^ i * r₂ ^ i * ((k - 1) ^ (n - i) * r₁ ^ (n - i)) =
          (-(1 : ℝ)) ^ i * (k + 1) ^ i * (k - 1) ^ (n - i) * (r₁ ^ i * r₂ ^ i) *
            r₁ ^ ((n : ℤ) - 2 * i) := by
        rw [neg_pow (k + 1), ← zpow_natCast r₁ i]
        calc
          _ = (-1 : ℝ) ^ i * (k + 1) ^ i * (k - 1) ^ (n - i) * r₂ ^ i * r₁ ^ (n - i) := by ring
          _ = (-1 : ℝ) ^ i * (k + 1) ^ i * (k - 1) ^ (n - i) * r₂ ^ i *
                (r₁ ^ (i : ℤ) * r₁ ^ ((n : ℤ) - 2 * i)) := by rw [hpow1]
          _ = _ := by ring
      have h2 : (-(k + 1) : ℝ) ^ i * r₁ ^ i * ((k - 1) ^ (n - i) * r₂ ^ (n - i)) =
          (-(1 : ℝ)) ^ i * (k + 1) ^ i * (k - 1) ^ (n - i) * (r₁ ^ i * r₂ ^ i) *
            r₂ ^ ((n : ℤ) - 2 * i) := by
        rw [neg_pow (k + 1), ← zpow_natCast r₂ i]
        calc
          _ = (-1 : ℝ) ^ i * (k + 1) ^ i * (k - 1) ^ (n - i) * r₁ ^ i * r₂ ^ (n - i) := by ring
          _ = (-1 : ℝ) ^ i * (k + 1) ^ i * (k - 1) ^ (n - i) * r₁ ^ i *
                (r₂ ^ (i : ℤ) * r₂ ^ ((n : ℤ) - 2 * i)) := by rw [hpow2]
          _ = _ := by ring
      rw [h1, h2]
      field_simp
    rw [hlhs]
    have ha : -(k + 1) * r₂ + (k - 1) * r₁ = -(-k * s + u) := by dsimp [r₁, r₂]; ring
    have hb : -(k + 1) * r₁ + (k - 1) * r₂ = -(k * s + u) := by dsimp [r₁, r₂]; ring
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [ha, hb, neg_pow (-k * s + u), neg_pow (k * s + u)]
    linear_combination
      (((-k * s + u) ^ n - (k * s + u) ^ n) / s) * hsign
  · have hD0 : D = 0 := hDzero.symm
    have hs0 : s = 0 := by simp [s, hD0]
    let r : ℝ := u / 2
    have hvr : v = -r ^ 2 := by dsimp [r]; linear_combination hD0 / 4
    have hrne : r ≠ 0 := fun hr => hg (by rw [hvr, hr]; norm_num)
    have hdouble (m : ℤ) : F m = (m : ℝ) * r ^ (m - 1) := by
      refine unique_twoSided_rec hg hF0 hF1 hrec (G := fun t => (t : ℝ) * r ^ (t - 1))
        (by simp) (by simp) (fun t => ?_) m
      have h1 : t + 2 - 1 = (t - 1) + 2 := by ring
      have h2 : t + 1 - 1 = (t - 1) + 1 := by ring
      rw [h1, h2, zpow_add₀ hrne, zpow_add₀ hrne, zpow_two, zpow_one, hvr]
      push_cast
      dsimp [r]
      ring
    have hrhs :
        (n : ℝ) * ∫ y in -k..k, (y * s + u) ^ (n - 1) = (n : ℝ) * (2 * k) * u ^ (n - 1) := by
      rw [hs0]
      simp only [mul_zero, zero_add, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrhs]
    have hstep :
        ∑ i ∈ range (n + 1), (-1 : ℝ) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i *
            (k - 1) ^ (n - i) * v ^ i * F ((n : ℤ) - 2 * i) =
          (-1 : ℝ) ^ (n + 1) * r ^ (n - 1) *
            ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (-(k + 1)) ^ i * (k - 1) ^ (n - i) *
              ((n : ℝ) - 2 * i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hdouble, hvr, neg_pow (r ^ 2), neg_pow (k + 1), ← pow_mul, ← zpow_natCast r (2 * i)]
      push_cast
      have hpow : r ^ (2 * (i : ℤ)) * r ^ ((n : ℤ) - 2 * i - 1) = r ^ (n - 1) := by
        rw [← zpow_add₀ hrne,
          show 2 * (i : ℤ) + ((n : ℤ) - 2 * i - 1) = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      calc
        _ = (-1 : ℝ) ^ (n + 1) * (n.choose i : ℝ) * ((-1 : ℝ) ^ i * (k + 1) ^ i) *
              (k - 1) ^ (n - i) * ((n : ℝ) - 2 * i) *
              (r ^ (2 * (i : ℤ)) * r ^ ((n : ℤ) - 2 * i - 1)) := by ring
        _ = _ := by rw [hpow]; ring
    rw [hstep, sum_choose_mul_sub_two_mul (-(k + 1)) (k - 1) hn]
    have hba : (k - 1) - -(k + 1) = 2 * k := by ring
    have hab : -(k + 1) + (k - 1) = -2 := by ring
    have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
      rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega, pow_mul]
      norm_num
    rw [hba, hab, show (-2 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (n - 1) * 2 ^ (n - 1) by
      rw [← mul_pow]; norm_num]
    have hru : r ^ (n - 1) * 2 ^ (n - 1) = u ^ (n - 1) := by
      rw [← mul_pow]
      dsimp [r]
      ring_nf
    calc
      _ = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n - 1)) * (n : ℝ) * (2 * k) *
            (r ^ (n - 1) * 2 ^ (n - 1)) := by ring
      _ = _ := by rw [hsign, hru, one_mul]

/-- **Binomial sum of Fibonacci numbers as an integral.** Let $F \colon \mathbb{Z} \to \mathbb{R}$
be a function whose value $F_m$ at every $m \ge 0$ is the $m$-th Fibonacci number (with $F_0 = 0$
and $F_1 = 1$) and which satisfies $F_{m+2} = F_{m+1} + F_m$ for every integer $m$. Then for every
real $k \ge 2$ and every integer $n \ge 1$,
$$\sum_{i=0}^{n} (-1)^{n+1} \binom{n}{i} (k+1)^i (k-1)^{n-i} F_{n-2i}
  = n \int_{-k}^{k} (\sqrt{5}\, y + 1)^{n-1} \, dy.$$

Source: Maribel Diaz Noguera, Rigoberto Flórez, José L. Ramírez, and Martha Romero Rojas,
*Catalan Identities for Generalized Fibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article florez11012023, Corollary 5.2 (`fq-2024-florez11012023-cor-5.2`). -/
public theorem fib_binomial_sum_eq_integral (F : ℤ → ℝ) (hF : ∀ m : ℕ, F m = Nat.fib m)
    (hrec : ∀ m : ℤ, F (m + 2) = F (m + 1) + F m) {k : ℝ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (n + 1), (-1) ^ (n + 1) * (n.choose i : ℝ) * (k + 1) ^ i * (k - 1) ^ (n - i) *
        F ((n : ℤ) - 2 * i) =
      n * ∫ y in -k..k, (Real.sqrt 5 * y + 1) ^ (n - 1) := by
  have h := gfp_fib_binomial_sum_eq_integral 1 1 0 (by norm_num) (by norm_num) F
    (fun m => by rw [hF m, gfp_fib_one_one]; simp)
    (fun m => by simpa using hrec m) hk hn
  have h5 : (1 : ℝ) + 4 = 5 := by norm_num
  simpa [h5, mul_comm (Real.sqrt 5)] using h

end

end MetaMathlibExt
