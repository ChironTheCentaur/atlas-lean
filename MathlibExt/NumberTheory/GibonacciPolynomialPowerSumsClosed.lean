/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.FibonacciPolynomialOddPowerSub
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSums
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeEvenIndex
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsCubeOddIndex
import MathlibExt.NumberTheory.GibonacciPolynomialPowerSumsFibPolyPowEvenSub
import MathlibExt.NumberTheory.LucasPolynomialOddPowerSub

/-!
# Infinite sums involving powers of gibonacci polynomials

We prove Theorems 1.2 and 1.4–1.8 and Corollaries 4.4–4.6 and 4.8–4.10 from Yinqi Lin and Bo Zhou,
*Infinite Sums Involving Powers of Gibonacci Polynomials*, The Fibonacci Quarterly 62 (2024),
Article linzhou02172024.

Each general theorem rewrites the summand via the Catalan identity (`gibonacciPoly_mul_sub_sq`)
and the even- or odd-power difference identity (`fibPoly_pow_odd_sub`, `lucasPoly_pow_even_sub`,
`lucasPoly_pow_odd_sub`) into a scaled telescoping difference of reciprocal powers, and then
evaluates the series using `tsum_inv_pow_gibonacciPoly_*`. The cubic and numerical Fibonacci/Lucas
corollaries follow by specializing `m = 1`, `k ∈ {1, 2}`, and `x = 1`.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

/-- The Fibonacci polynomials `f_n(x)`. -/
local notation "𝔣" => generalizedFibonacciPolynomial 0 1 X 1

/-- The Lucas polynomials `ℓ_n(x)`. -/
local notation "𝔩" => generalizedFibonacciPolynomial 2 X X 1

/-- The paper's lower summation limit `L`: `(k + 1)/2` for odd `k`, `k/2 + 1` for even `k`. -/
local notation "𝔏[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2 + 1)

/-- The paper's lower summation limit `M`: `(k + 1)/2` for odd `k`, `k/2` for even `k`. -/
local notation "𝔐[" k "]" => ite (Odd k) ((k + 1) / 2) (k / 2)

/-- The paper's index `s`: `2r - 1` for odd `k`, `2r` for even `k`. -/
local notation "𝔰[" k ", " r "]" => ite (Odd k) (2 * r - 1) (2 * r)

/-- The paper's index `t`: `2r` for odd `k`, `2r - 1` for even `k`. -/
local notation "𝔱[" k ", " r "]" => ite (Odd k) (2 * r) (2 * r - 1)

private theorem aeval_fibPoly_pos {x : ℝ} (hx : 0 < x) {i : ℕ} (hi : 0 < i) :
    0 < aeval x (𝔣 i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  clear hi
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hx
  | more j ih₀ ih₁ =>
    have hrec : aeval x (𝔣 (j + 2 + 1)) = x * aeval x (𝔣 (j + 1 + 1)) + aeval x (𝔣 (j + 1)) := by
      rw [show j + 2 + 1 = (j + 1) + 2 by omega, generalizedFibonacciPolynomial_add_two]
      simp [show j + 1 + 1 = j + 2 by omega]
    rw [hrec]
    exact add_pos (mul_pos hx ih₁) ih₀

private theorem aeval_lucasPoly_pos {x : ℝ} (hx : 0 < x) (i : ℕ) : 0 < aeval x (𝔩 i) := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [map_ofNat]
  | one => simpa using hx
  | more i ih₀ ih₁ =>
    have hrec : aeval x (𝔩 (i + 2)) = x * aeval x (𝔩 (i + 1)) + aeval x (𝔩 i) := by
      rw [generalizedFibonacciPolynomial_add_two]
      simp
    rw [hrec]
    exact add_pos (mul_pos hx ih₁) ih₀

private theorem aeval_fibPoly_one (n : ℕ) : aeval (1 : ℝ) (𝔣 n) = (Nat.fib n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
    rw [generalizedFibonacciPolynomial_add_two, Nat.fib_add_two]
    simp [ih₀, ih₁, add_comm]

private theorem aeval_lucasPoly_one (n : ℕ) : aeval (1 : ℝ) (𝔩 n) = (lucasNumber n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasNumber, map_ofNat]
  | one => simp [lucasNumber]
  | more n ih₀ ih₁ =>
    rw [generalizedFibonacciPolynomial_add_two, lucasNumber]
    simp [ih₀, ih₁]

private theorem two_mul_L_eq (k : ℕ) : 2 * 𝔏[k] = k + (if Odd k then 1 else 2) := by
  by_cases ho : Odd k
  · simp only [ite_eq_left ho]
    obtain ⟨t, ht⟩ := ho
    omega
  · simp only [ite_eq_right ho]
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp ho
    omega

private theorem two_mul_M_add_one_eq (k : ℕ) :
    2 * 𝔐[k] + 1 = k + (if Odd k then 2 else 1) := by
  by_cases ho : Odd k
  · simp only [ite_eq_left ho]
    obtain ⟨t, ht⟩ := ho
    omega
  · simp only [ite_eq_right ho]
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp ho
    omega

private theorem neg_one_pow_even_add {R : Type*} [CommRing R] (n k : ℕ) :
    (-1 : R) ^ (2 * n + k) = (-1 : R) ^ k := by
  rw [pow_add, (even_two_mul n).neg_one_pow, one_mul]

private theorem neg_one_pow_odd_add {R : Type*} [CommRing R] (n k : ℕ) :
    (-1 : R) ^ (2 * n + 1 + k) = (-1 : R) ^ (k + 1) := by
  rw [show 2 * n + 1 + k = 2 * n + (k + 1) by omega, neg_one_pow_even_add]

/-- **Even-power sums with even-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, and let $k$ and $m$ be positive integers. Put $L = (k + 1)/2$ and $s_r = 2r - 1$ if $k$
is odd, and $L = k/2 + 1$ and $s_r = 2r$ if $k$ is even. Then
$$\sum_{n \ge L} \frac{\sum_{j=0}^{m-1} \binom{2m}{j} (-1)^{kj} f_{2k(m-j)} f_{4n(m-j)}}
{\left(\ell_{2n}^2 + (-1)^k (x^2 + 4) f_k^2\right)^{2m}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{s_r}^{2m}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.2 (`fq-2024-linzhou02172024-thm-1.2`). -/
public theorem tsum_lucasPoly_even_pow_even_index {x : ℝ} (hx : 0 < x) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) :
    ∑' n : ℕ, (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
          aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 (4 * (n + 𝔏[k]) * (m - j)))) /
        (aeval x (𝔩 (2 * (n + 𝔏[k]))) ^ 2 + (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 𝔰[k, r]) ^ (2 * m) := by
  have _ := hk
  let d : ℕ := if Odd k then 1 else 2
  have hstart : 2 * 𝔏[k] = k + d := two_mul_L_eq k
  have hx4 : x ^ 2 + 4 ≠ 0 := by positivity
  calc
    _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) *
        (1 / aeval x (𝔩 (2 * n + d)) ^ (2 * m) -
          1 / aeval x (𝔩 (2 * n + d + 2 * k)) ^ (2 * m)) := by
      refine tsum_congr fun n => ?_
      let N := 2 * (n + 𝔏[k])
      have hle : k ≤ N := by dsimp only [N]; omega
      have hlo : N - k = 2 * n + d := by dsimp only [N]; omega
      have hhi : N + k = 2 * n + d + 2 * k := by dsimp only [N]; omega
      have hsign : (-1 : ℝ) ^ (N + k) = (-1) ^ k := neg_one_pow_even_add (n + 𝔏[k]) k
      have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
      simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, aeval_X,
        hsign] at hcat
      have hden : aeval x (𝔩 N) ^ 2 + (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2 =
          aeval x (𝔩 (N - k)) * aeval x (𝔩 (N + k)) := by linear_combination -hcat
      have hnum := congrArg (aeval x) (lucasPoly_pow_even_sub hle m)
      simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
        map_natCast, aeval_X] at hnum
      simp_rw [pow_mul (-1 : ℝ) (N + k), hsign, ← pow_mul (-1 : ℝ) k] at hnum
      have h2N : 2 * N = 4 * (n + 𝔏[k]) := by dsimp only [N]; omega
      rw [h2N] at hnum
      have hS : (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
            aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 (4 * (n + 𝔏[k]) * (m - j)))) =
          1 / (x ^ 2 + 4) *
            (aeval x (𝔩 (N + k)) ^ (2 * m) - aeval x (𝔩 (N - k)) ^ (2 * m)) := by
        rw [hnum]
        field_simp
      change (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ (k * j) *
            aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 (4 * (n + 𝔏[k]) * (m - j)))) /
          (aeval x (𝔩 N) ^ 2 + (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m) = _
      have hne1 : aeval x (𝔩 (2 * n + d)) ^ (2 * m) ≠ 0 :=
        pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
      have hne2 : aeval x (𝔩 (2 * n + d + 2 * k)) ^ (2 * m) ≠ 0 :=
        pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
      rw [hS, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2, one_mul, mul_one]
    _ = 1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 𝔰[k, r]) ^ (2 * m) := by
      rw [tsum_mul_left]
      congr 1
      by_cases ho : Odd k
      · simp only [d, ite_eq_left ho]
        exact tsum_inv_pow_gibonacciPoly_sub_odd hx (Or.inr rfl) ho (by omega)
      · simp only [d, ite_eq_right ho]
        exact tsum_inv_pow_gibonacciPoly_sub_even hx (Or.inr rfl)
          (Nat.not_odd_iff_even.mp ho) (by omega)

/-- **Even-power sums with odd-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, and let $k$ and $m$ be positive integers. Put $M = (k + 1)/2$ and $t_r = 2r$ if $k$ is
odd, and $M = k/2$ and $t_r = 2r - 1$ if $k$ is even. Then
$$\sum_{n \ge M} \frac{\sum_{j=0}^{m-1} \binom{2m}{j} (-1)^{(k+1)j} f_{2k(m-j)} f_{(4n+2)(m-j)}}
{\left(\ell_{2n+1}^2 - (-1)^k (x^2 + 4) f_k^2\right)^{2m}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{t_r}^{2m}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.4 (`fq-2024-linzhou02172024-thm-1.4`). -/
public theorem tsum_lucasPoly_even_pow_odd_index {x : ℝ} (hx : 0 < x) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) :
    ∑' n : ℕ, (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ ((k + 1) * j) *
          aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 ((4 * (n + 𝔐[k]) + 2) * (m - j)))) /
        (aeval x (𝔩 (2 * (n + 𝔐[k]) + 1)) ^ 2 - (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^
          (2 * m) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 𝔱[k, r]) ^ (2 * m) := by
  have _ := hk
  let d : ℕ := if Odd k then 2 else 1
  have hstart : 2 * 𝔐[k] + 1 = k + d := two_mul_M_add_one_eq k
  have hx4 : x ^ 2 + 4 ≠ 0 := by positivity
  calc
    _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) *
        (1 / aeval x (𝔩 (2 * n + d)) ^ (2 * m) -
          1 / aeval x (𝔩 (2 * n + d + 2 * k)) ^ (2 * m)) := by
      refine tsum_congr fun n => ?_
      let N := 2 * (n + 𝔐[k]) + 1
      have hle : k ≤ N := by dsimp only [N]; omega
      have hlo : N - k = 2 * n + d := by dsimp only [N]; omega
      have hhi : N + k = 2 * n + d + 2 * k := by dsimp only [N]; omega
      have hsign : (-1 : ℝ) ^ (N + k) = (-1) ^ (k + 1) := neg_one_pow_odd_add (n + 𝔐[k]) k
      have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
      simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, aeval_X,
        hsign, pow_succ (-1 : ℝ) k] at hcat
      have hden : aeval x (𝔩 N) ^ 2 - (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2 =
          aeval x (𝔩 (N - k)) * aeval x (𝔩 (N + k)) := by linear_combination -hcat
      have hnum := congrArg (aeval x) (lucasPoly_pow_even_sub hle m)
      simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
        map_natCast, aeval_X] at hnum
      simp_rw [pow_mul (-1 : ℝ) (N + k), hsign, ← pow_mul (-1 : ℝ) (k + 1)] at hnum
      have h2N : 2 * N = 4 * (n + 𝔐[k]) + 2 := by dsimp only [N]; omega
      rw [h2N] at hnum
      have hS : (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ ((k + 1) * j) *
            aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 ((4 * (n + 𝔐[k]) + 2) * (m - j)))) =
          1 / (x ^ 2 + 4) *
            (aeval x (𝔩 (N + k)) ^ (2 * m) - aeval x (𝔩 (N - k)) ^ (2 * m)) := by
        rw [hnum]
        field_simp
      change (∑ j ∈ Finset.range m, ((2 * m).choose j : ℝ) * (-1) ^ ((k + 1) * j) *
            aeval x (𝔣 (2 * k * (m - j))) * aeval x (𝔣 ((4 * (n + 𝔐[k]) + 2) * (m - j)))) /
          (aeval x (𝔩 N) ^ 2 - (-1) ^ k * (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m) = _
      have hne1 : aeval x (𝔩 (2 * n + d)) ^ (2 * m) ≠ 0 :=
        pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
      have hne2 : aeval x (𝔩 (2 * n + d + 2 * k)) ^ (2 * m) ≠ 0 :=
        pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
      rw [hS, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2, one_mul, mul_one]
    _ = 1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 𝔱[k, r]) ^ (2 * m) := by
      rw [tsum_mul_left]
      congr 1
      by_cases ho : Odd k
      · simp only [d, ite_eq_left ho]
        exact tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inr rfl) ho (by omega)
      · simp only [d, ite_eq_right ho]
        exact tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inr rfl)
          (Nat.not_odd_iff_even.mp ho) (by omega)

/-- **Odd-power series over even-indexed Fibonacci polynomials.** Let $x > 0$ be real, let $f_n$
and $\ell_n$ denote the Fibonacci and Lucas polynomials evaluated at $x$, given by $f_0 = 0$,
$f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and the recurrence $z_{n+2} = x z_{n+1} + z_n$ for both, and
let $k$ be a positive integer and $m$ a natural number. Put $L = (k + 1)/2$ if $k$ is odd and
$L = k/2 + 1$ if $k$ is even. If $k$ is odd, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} f_{2(n+L)(2m+1-2j)}
\ell_{k(2m+1-2j)}}{\left(f_{2(n+L)}^2 + f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r-1}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} (-1)^j \ell_{2(n+L)(2m+1-2j)}
f_{k(2m+1-2j)}}{\left(f_{2(n+L)}^2 - f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r}^{2m+1}}.$$

These are the source's sums over $n \ge L$ with the summation index shifted to start at $0$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.5 (`fq-2024-linzhou02172024-thm-1.5`). -/
public theorem tsum_fibPoly_odd_pow_even_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔣 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔏[k]))) ^ 2 + aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r - 1)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔩 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔏[k]))) ^ 2 - aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r)) ^ (2 * m + 1)) := by
  have _ := hk
  have hstart := two_mul_L_eq k
  constructor
  · intro ho
    simp only [ite_eq_left ho] at hstart ⊢
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m *
          (1 / aeval x (𝔣 (2 * n + 1)) ^ (2 * m + 1) -
            1 / aeval x (𝔣 (2 * n + 1 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + (k + 1) / 2)
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 1 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 1 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).1
        have hs : (-1 : ℝ) ^ (N + k + 1) = 1 := by
          rw [show N + k + 1 = 2 * (n + (k + 1) / 2) + (k + 1) by dsimp only [N]; omega,
            neg_one_pow_even_add, pow_succ, ho.neg_one_pow]
          norm_num
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, hs, one_mul] at hcat
        have hden : aeval x (𝔣 N) ^ 2 + aeval x (𝔣 k) ^ 2 =
            aeval x (𝔣 (N - k)) * aeval x (𝔣 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub hle m).1 ho)
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ (N * j) = 1 := by
          rw [pow_mul, (even_two_mul (n + (k + 1) / 2)).neg_one_pow, one_pow]
        simp_rw [hsignN, mul_one] at hnum
        have hne1 : aeval x (𝔣 (2 * n + 1)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        have hne2 : aeval x (𝔣 (2 * n + 1 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
              aeval x (𝔣 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔣 N) ^ 2 + aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [← hnum, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2,
          one_mul, mul_one]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_odd hx (Or.inl rfl) ho (by omega)]
  · intro he
    have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    simp only [ite_eq_right hno] at hstart ⊢
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m *
          (1 / aeval x (𝔣 (2 * n + 2)) ^ (2 * m + 1) -
            1 / aeval x (𝔣 (2 * n + 2 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + (k / 2 + 1))
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 2 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 2 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).1
        have hs : (-1 : ℝ) ^ (N + k + 1) = -1 := by
          rw [show N + k + 1 = 2 * (n + (k / 2 + 1)) + (k + 1) by dsimp only [N]; omega,
            neg_one_pow_even_add, pow_succ, he.neg_one_pow]
          norm_num
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, hs, neg_one_mul] at hcat
        have hden : aeval x (𝔣 N) ^ 2 - aeval x (𝔣 k) ^ 2 =
            aeval x (𝔣 (N - k)) * aeval x (𝔣 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub hle m).2 he)
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ ((N + 1) * j) = (-1) ^ j := by
          rw [pow_mul, pow_succ, (even_two_mul (n + (k / 2 + 1))).neg_one_pow, one_mul]
        simp_rw [hsignN] at hnum
        have hne1 : aeval x (𝔣 (2 * n + 2)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        have hne2 : aeval x (𝔣 (2 * n + 2 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
              aeval x (𝔩 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔣 N) ^ 2 - aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [← hnum, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2,
          one_mul, mul_one]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_even hx (Or.inl rfl) he (by omega)]

/-- **Odd-power sums with even-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, let $k$ be a positive integer and $m$ a natural number, and put $L = (k + 1)/2$ if $k$ is
odd and $L = k/2 + 1$ if $k$ is even. If $k$ is odd, then
$$\sum_{n \ge L} \frac{\sum_{j=0}^{m} (-1)^j \binom{2m+1}{j} \ell_{2n(2m+1-2j)} \ell_{k(2m+1-2j)}}
{\left(\ell_{2n}^2 - (x^2 + 4) f_k^2\right)^{2m+1}}
= \sum_{r=1}^{k} \frac{1}{\ell_{2r-1}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n \ge L} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} f_{2n(2m+1-2j)} f_{k(2m+1-2j)}}
{\left(\ell_{2n}^2 + (x^2 + 4) f_k^2\right)^{2m+1}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{2r}^{2m+1}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.6 (`fq-2024-linzhou02172024-thm-1.6`). -/
public theorem tsum_lucasPoly_odd_pow_even_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔩 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔏[k]))) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r - 1)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔣 (2 * (n + 𝔏[k]) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔏[k]))) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r)) ^ (2 * m + 1)) := by
  have _ := hk
  have hstart := two_mul_L_eq k
  have hx4 : x ^ 2 + 4 ≠ 0 := by positivity
  constructor
  · intro ho
    simp only [ite_eq_left ho] at hstart ⊢
    calc
      _ = ∑' n : ℕ, (1 / aeval x (𝔩 (2 * n + 1)) ^ (2 * m + 1) -
            1 / aeval x (𝔩 (2 * n + 1 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + (k + 1) / 2)
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 1 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 1 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
        have hs : (-1 : ℝ) ^ (N + k) = -1 := by
          rw [neg_one_pow_even_add, ho.neg_one_pow]
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, aeval_X,
          hs, neg_one_mul] at hcat
        have hden : aeval x (𝔩 N) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2 =
            aeval x (𝔩 (N - k)) * aeval x (𝔩 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hle m).1 ho)
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ ((N + 1) * j) = (-1) ^ j := by
          rw [pow_mul, pow_succ, (even_two_mul (n + (k + 1) / 2)).neg_one_pow, one_mul]
        simp_rw [hsignN] at hnum
        have hne1 : aeval x (𝔩 (2 * n + 1)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        have hne2 : aeval x (𝔩 (2 * n + 1 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
              aeval x (𝔩 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔩 N) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [← hnum, hden, mul_pow, hlo, hhi, div_sub_div _ _ hne1 hne2, one_mul, mul_one]
      _ = _ := tsum_inv_pow_gibonacciPoly_sub_odd hx (Or.inr rfl) ho (by omega)
  · intro he
    have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    simp only [ite_eq_right hno] at hstart ⊢
    calc
      _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) *
          (1 / aeval x (𝔩 (2 * n + 2)) ^ (2 * m + 1) -
            1 / aeval x (𝔩 (2 * n + 2 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + (k / 2 + 1))
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 2 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 2 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
        have hs : (-1 : ℝ) ^ (N + k) = 1 := by
          rw [neg_one_pow_even_add, he.neg_one_pow]
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, aeval_X,
          hs, one_mul] at hcat
        have hden : aeval x (𝔩 N) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2 =
            aeval x (𝔩 (N - k)) * aeval x (𝔩 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hle m).2 he)
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ (N * j) = 1 := by
          rw [pow_mul, (even_two_mul (n + (k / 2 + 1))).neg_one_pow, one_pow]
        simp_rw [hsignN, mul_one] at hnum
        have hS : (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
              aeval x (𝔣 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) =
            1 / (x ^ 2 + 4) *
              (aeval x (𝔩 (N + k)) ^ (2 * m + 1) - aeval x (𝔩 (N - k)) ^ (2 * m + 1)) := by
          rw [hnum]
          field_simp
        have hne1 : aeval x (𝔩 (2 * n + 2)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        have hne2 : aeval x (𝔩 (2 * n + 2 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
              aeval x (𝔣 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔩 N) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [hS, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2, one_mul, mul_one]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_sub_even hx (Or.inr rfl) he (by omega)]

/-- **Odd-power series over odd-indexed Fibonacci polynomials.** Let $x > 0$ be real, let $f_n$
and $\ell_n$ denote the Fibonacci and Lucas polynomials evaluated at $x$, given by $f_0 = 0$,
$f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and the recurrence $z_{n+2} = x z_{n+1} + z_n$ for both, and
let $k$ be a positive integer and $m$ a natural number. Put $M = (k + 1)/2$ if $k$ is odd and
$M = k/2$ if $k$ is even. If $k$ is odd, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} (-1)^j f_{(2(n+M)+1)(2m+1-2j)}
\ell_{k(2m+1-2j)}}{\left(f_{2(n+M)+1}^2 - f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n=0}^{\infty} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} \ell_{(2(n+M)+1)(2m+1-2j)}
f_{k(2m+1-2j)}}{\left(f_{2(n+M)+1}^2 + f_k^2\right)^{2m+1}} =
(x^2 + 4)^m \sum_{r=1}^{k} \frac{1}{f_{2r-1}^{2m+1}}.$$

These are the source's sums over $n \ge M$ with the summation index shifted to start at $0$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.7 (`fq-2024-linzhou02172024-thm-1.7`). -/
public theorem tsum_fibPoly_odd_pow_odd_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔣 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔐[k]) + 1)) ^ 2 - aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔩 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔣 (2 * (n + 𝔐[k]) + 1)) ^ 2 + aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      (x ^ 2 + 4) ^ m * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔣 (2 * r - 1)) ^ (2 * m + 1)) := by
  have _ := hk
  have hstart := two_mul_M_add_one_eq k
  constructor
  · intro ho
    simp only [ite_eq_left ho] at hstart ⊢
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m *
          (1 / aeval x (𝔣 (2 * n + 2)) ^ (2 * m + 1) -
            1 / aeval x (𝔣 (2 * n + 2 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + (k + 1) / 2) + 1
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 2 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 2 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).1
        have hs : (-1 : ℝ) ^ (N + k + 1) = -1 := by
          rw [show N + k + 1 = 2 * (n + (k + 1) / 2 + 1) + k by dsimp only [N]; omega,
            neg_one_pow_even_add, ho.neg_one_pow]
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, hs, neg_one_mul] at hcat
        have hden : aeval x (𝔣 N) ^ 2 - aeval x (𝔣 k) ^ 2 =
            aeval x (𝔣 (N - k)) * aeval x (𝔣 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub hle m).1 ho)
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ (N * j) = (-1) ^ j := by
          rw [pow_mul, pow_succ, (even_two_mul (n + (k + 1) / 2)).neg_one_pow, one_mul]
        simp_rw [hsignN] at hnum
        have hne1 : aeval x (𝔣 (2 * n + 2)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        have hne2 : aeval x (𝔣 (2 * n + 2 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
              aeval x (𝔣 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔣 N) ^ 2 - aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [← hnum, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2,
          one_mul, mul_one]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inl rfl) ho (by omega)]
  · intro he
    have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    simp only [ite_eq_right hno] at hstart ⊢
    calc
      _ = ∑' n : ℕ, (x ^ 2 + 4) ^ m *
          (1 / aeval x (𝔣 (2 * n + 1)) ^ (2 * m + 1) -
            1 / aeval x (𝔣 (2 * n + 1 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + k / 2) + 1
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 1 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 1 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).1
        have hs : (-1 : ℝ) ^ (N + k + 1) = 1 := by
          rw [show N + k + 1 = 2 * (n + k / 2 + 1) + k by dsimp only [N]; omega,
            neg_one_pow_even_add, he.neg_one_pow]
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, hs, one_mul] at hcat
        have hden : aeval x (𝔣 N) ^ 2 + aeval x (𝔣 k) ^ 2 =
            aeval x (𝔣 (N - k)) * aeval x (𝔣 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((fibPoly_pow_odd_sub hle m).2 he)
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ ((N + 1) * j) = 1 := by
          rw [pow_mul, show N + 1 = 2 * (n + k / 2 + 1) by dsimp only [N]; omega,
            (even_two_mul _).neg_one_pow, one_pow]
        simp_rw [hsignN, mul_one] at hnum
        have hne1 : aeval x (𝔣 (2 * n + 1)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        have hne2 : aeval x (𝔣 (2 * n + 1 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_fibPoly_pos hx (by omega)).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
              aeval x (𝔩 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔣 N) ^ 2 + aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [← hnum, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2,
          one_mul, mul_one]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inl rfl) he (by omega)]

/-- **Odd-power sums with odd-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$
denote the Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$,
$\ell_1 = x$ and $g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number
$x > 0$, let $k$ be a positive integer and $m$ a natural number, and put $M = (k + 1)/2$ if $k$ is
odd and $M = k/2$ if $k$ is even. If $k$ is odd, then
$$\sum_{n \ge M} \frac{\sum_{j=0}^{m} \binom{2m+1}{j} \ell_{(2n+1)(2m+1-2j)} \ell_{k(2m+1-2j)}}
{\left(\ell_{2n+1}^2 + (x^2 + 4) f_k^2\right)^{2m+1}}
= \sum_{r=1}^{k} \frac{1}{\ell_{2r}^{2m+1}},$$
and if $k$ is even, then
$$\sum_{n \ge M} \frac{\sum_{j=0}^{m} (-1)^j \binom{2m+1}{j} f_{(2n+1)(2m+1-2j)} f_{k(2m+1-2j)}}
{\left(\ell_{2n+1}^2 - (x^2 + 4) f_k^2\right)^{2m+1}}
= \frac{1}{x^2 + 4} \sum_{r=1}^{k} \frac{1}{\ell_{2r-1}^{2m+1}}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Theorem 1.8 (`fq-2024-linzhou02172024-thm-1.8`). -/
public theorem tsum_lucasPoly_odd_pow_odd_index {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : 0 < k) (m : ℕ) :
    (Odd k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
          aeval x (𝔩 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔐[k]) + 1)) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^
          (2 * m + 1) =
      ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r)) ^ (2 * m + 1)) ∧
    (Even k → ∑' n : ℕ, (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
          aeval x (𝔣 ((2 * (n + 𝔐[k]) + 1) * (2 * m + 1 - 2 * j))) *
            aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
        (aeval x (𝔩 (2 * (n + 𝔐[k]) + 1)) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) =
      1 / (x ^ 2 + 4) * ∑ r ∈ Finset.Icc 1 k, 1 / aeval x (𝔩 (2 * r - 1)) ^ (2 * m + 1)) := by
  have _ := hk
  have hstart := two_mul_M_add_one_eq k
  have hx4 : x ^ 2 + 4 ≠ 0 := by positivity
  constructor
  · intro ho
    simp only [ite_eq_left ho] at hstart ⊢
    calc
      _ = ∑' n : ℕ, (1 / aeval x (𝔩 (2 * n + 2)) ^ (2 * m + 1) -
            1 / aeval x (𝔩 (2 * n + 2 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + (k + 1) / 2) + 1
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 2 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 2 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
        have hs : (-1 : ℝ) ^ (N + k) = 1 := by
          rw [neg_one_pow_odd_add, pow_succ, ho.neg_one_pow]
          norm_num
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, aeval_X,
          hs, one_mul] at hcat
        have hden : aeval x (𝔩 N) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2 =
            aeval x (𝔩 (N - k)) * aeval x (𝔩 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hle m).1 ho)
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_sum, map_natCast] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ ((N + 1) * j) = 1 := by
          rw [pow_mul, show N + 1 = 2 * (n + (k + 1) / 2 + 1) by dsimp only [N]; omega,
            (even_two_mul _).neg_one_pow, one_pow]
        simp_rw [hsignN, mul_one] at hnum
        have hne1 : aeval x (𝔩 (2 * n + 2)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        have hne2 : aeval x (𝔩 (2 * n + 2 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) *
              aeval x (𝔩 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔩 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔩 N) ^ 2 + (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [← hnum, hden, mul_pow, hlo, hhi, div_sub_div _ _ hne1 hne2, one_mul, mul_one]
      _ = _ := tsum_inv_pow_gibonacciPoly_succ_sub_odd hx (Or.inr rfl) ho (by omega)
  · intro he
    have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr he
    simp only [ite_eq_right hno] at hstart ⊢
    calc
      _ = ∑' n : ℕ, 1 / (x ^ 2 + 4) *
          (1 / aeval x (𝔩 (2 * n + 1)) ^ (2 * m + 1) -
            1 / aeval x (𝔩 (2 * n + 1 + 2 * k)) ^ (2 * m + 1)) := by
        refine tsum_congr fun n => ?_
        let N := 2 * (n + k / 2) + 1
        have hle : k ≤ N := by dsimp only [N]; omega
        have hlo : N - k = 2 * n + 1 := by dsimp only [N]; omega
        have hhi : N + k = 2 * n + 1 + 2 * k := by dsimp only [N]; omega
        have hcat := congrArg (aeval x) (gibonacciPoly_mul_sub_sq hle).2
        have hs : (-1 : ℝ) ^ (N + k) = -1 := by
          rw [neg_one_pow_odd_add, pow_succ, he.neg_one_pow]
          norm_num
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, aeval_X,
          hs, neg_one_mul] at hcat
        have hden : aeval x (𝔩 N) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2 =
            aeval x (𝔩 (N - k)) * aeval x (𝔩 (N + k)) := by linear_combination -hcat
        have hnum := congrArg (aeval x) ((lucasPoly_pow_odd_sub hle m).2 he)
        simp only [map_sub, map_mul, map_add, map_pow, map_neg, map_one, map_ofNat, map_sum,
          map_natCast, aeval_X] at hnum
        have hsignN (j : ℕ) : (-1 : ℝ) ^ (N * j) = (-1) ^ j := by
          rw [pow_mul, pow_succ, (even_two_mul (n + k / 2)).neg_one_pow, one_mul]
        simp_rw [hsignN] at hnum
        have hS : (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
              aeval x (𝔣 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) =
            1 / (x ^ 2 + 4) *
              (aeval x (𝔩 (N + k)) ^ (2 * m + 1) - aeval x (𝔩 (N - k)) ^ (2 * m + 1)) := by
          rw [hnum]
          field_simp
        have hne1 : aeval x (𝔩 (2 * n + 1)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        have hne2 : aeval x (𝔩 (2 * n + 1 + 2 * k)) ^ (2 * m + 1) ≠ 0 :=
          pow_ne_zero _ (aeval_lucasPoly_pos hx _).ne'
        change (∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) * (-1) ^ j *
              aeval x (𝔣 (N * (2 * m + 1 - 2 * j))) * aeval x (𝔣 (k * (2 * m + 1 - 2 * j)))) /
            (aeval x (𝔩 N) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 k) ^ 2) ^ (2 * m + 1) = _
        rw [hS, hden, mul_pow, hlo, hhi, mul_div_assoc, div_sub_div _ _ hne1 hne2, one_mul, mul_one]
      _ = _ := by
        rw [tsum_mul_left, tsum_inv_pow_gibonacciPoly_succ_sub_even hx (Or.inr rfl) he (by omega)]

/-- **Cubic series over even-indexed Lucas polynomials.** Let $x > 0$ be real, and let $f_n$ and
$\ell_n$ denote the Fibonacci and Lucas polynomials evaluated at $x$, given by $f_0 = 0$,
$f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and the recurrence $z_{n+2} = x z_{n+1} + z_n$ for both. Then
$$\sum_{n=1}^{\infty} \frac{(x^3 + 3x) \ell_{6n} - 3x \ell_{2n}}
{\left(\ell_{2n}^2 - (x^2 + 4)\right)^3} = \frac{1}{x^3}$$
and
$$\sum_{n=2}^{\infty} \frac{x(x^4 + 4x^2 + 3) f_{6n} + 3x f_{2n}}
{\left(\ell_{2n}^2 + (x^2 + 4) x^2\right)^3} =
\frac{1}{x^2 + 4} \left(\frac{1}{(x^2 + 2)^3} + \frac{1}{(x^4 + 4x^2 + 2)^3}\right).$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.5 (`fq-2024-linzhou02172024-cor-4.5`). -/
public theorem tsum_lucasPoly_cube_even_index {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, ((x ^ 3 + 3 * x) * aeval x (𝔩 (6 * (n + 1))) - 3 * x * aeval x (𝔩 (2 * (n + 1)))) /
        (aeval x (𝔩 (2 * (n + 1))) ^ 2 - (x ^ 2 + 4)) ^ 3 =
      1 / x ^ 3 ∧
      ∑' n : ℕ, (x * (x ^ 4 + 4 * x ^ 2 + 3) * aeval x (𝔣 (6 * (n + 2))) +
          3 * x * aeval x (𝔣 (2 * (n + 2)))) /
          (aeval x (𝔩 (2 * (n + 2))) ^ 2 + (x ^ 2 + 4) * x ^ 2) ^ 3 =
        1 / (x ^ 2 + 4) * (1 / (x ^ 2 + 2) ^ 3 + 1 / (x ^ 4 + 4 * x ^ 2 + 2) ^ 3) := by
  have hf₁ : aeval x (𝔣 1) = 1 := by simp
  have hf₂ : aeval x (𝔣 2) = x := by simp
  have hf₆ : aeval x (𝔣 6) = x * (x ^ 4 + 4 * x ^ 2 + 3) := by simp; ring
  have hl₁ : aeval x (𝔩 1) = x := by simp
  have hl₂ : aeval x (𝔩 2) = x ^ 2 + 2 := by simp [map_ofNat]; ring
  have hl₃ : aeval x (𝔩 3) = x ^ 3 + 3 * x := by simp [map_ofNat]; ring
  have hl₄ : aeval x (𝔩 4) = x ^ 4 + 4 * x ^ 2 + 2 := by simp [map_ofNat]; ring
  constructor
  · have h := (tsum_lucasPoly_odd_pow_even_index hx (k := 1) (by decide) 1).1 (by decide)
    have hL1 : 𝔏[1] = 1 := by decide
    simp only [hL1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Finset.Icc_self, Finset.sum_singleton] at h
    convert h using 1
    · refine tsum_congr fun n => ?_
      have h6 : 2 * (n + 1) * (2 * 1 + 1 - 2 * 0) = 6 * (n + 1) := by omega
      have h2 : 2 * (n + 1) * (2 * 1 + 1 - 2 * 1) = 2 * (n + 1) := by omega
      rw [h6, h2]
      norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right,
        Nat.choose_one_right, pow_zero, pow_one, one_pow, mul_one, one_mul,
        hf₁, hl₁, hl₃]
      ring
    · norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hl₁]
  · have h := (tsum_lucasPoly_odd_pow_even_index hx (k := 2) (by decide) 1).2 (by decide)
    have hL2 : 𝔏[2] = 2 := by decide
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [hL2, hIcc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
    convert h using 1
    · refine tsum_congr fun n => ?_
      have h6 : 2 * (n + 2) * (2 * 1 + 1 - 2 * 0) = 6 * (n + 2) := by omega
      have h2 : 2 * (n + 2) * (2 * 1 + 1 - 2 * 1) = 2 * (n + 2) := by omega
      rw [h6, h2]
      norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right,
        Nat.choose_one_right, one_mul, hf₂, hf₆]
      ring
    · norm_num only [Nat.reduceMul, Nat.reduceAdd, hl₂, hl₄]

/-- **Cubic sums with odd-index Lucas polynomial denominators.** Let $f_n$ and $\ell_n$ denote the
Fibonacci and Lucas polynomials, given by $f_0 = 0$, $f_1 = 1$, $\ell_0 = 2$, $\ell_1 = x$ and
$g_{n+2} = x g_{n+1} + g_n$ for $g \in \{f, \ell\}$, evaluated at a real number $x > 0$. Then
$$\sum_{n \ge 1} \frac{(x^3 + 3x) \ell_{6n+3} + 3x \ell_{2n+1}}{(\ell_{2n+1}^2 + x^2 + 4)^3}
= \frac{1}{(x^2 + 2)^3}$$
and
$$\sum_{n \ge 1} \frac{x (x^4 + 4x^2 + 3) f_{6n+3} - 3x f_{2n+1}}{(\ell_{2n+1}^2 - x^2 (x^2 + 4))^3}
= \frac{(x^2 + 3)^3 + 1}{x^3 (x^2 + 4) (x^2 + 3)^3}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.9 (`fq-2024-linzhou02172024-cor-4.9`). -/
public theorem tsum_lucasPoly_cube_odd_index {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, ((x ^ 3 + 3 * x) * aeval x (𝔩 (6 * (n + 1) + 3)) +
          3 * x * aeval x (𝔩 (2 * (n + 1) + 1))) /
        (aeval x (𝔩 (2 * (n + 1) + 1)) ^ 2 + x ^ 2 + 4) ^ 3 =
      1 / (x ^ 2 + 2) ^ 3 ∧
      ∑' n : ℕ, (x * (x ^ 4 + 4 * x ^ 2 + 3) * aeval x (𝔣 (6 * (n + 1) + 3)) -
          3 * x * aeval x (𝔣 (2 * (n + 1) + 1))) /
          (aeval x (𝔩 (2 * (n + 1) + 1)) ^ 2 - x ^ 2 * (x ^ 2 + 4)) ^ 3 =
        ((x ^ 2 + 3) ^ 3 + 1) / (x ^ 3 * (x ^ 2 + 4) * (x ^ 2 + 3) ^ 3) := by
  have hf₁ : aeval x (𝔣 1) = 1 := by simp
  have hf₂ : aeval x (𝔣 2) = x := by simp
  have hf₆ : aeval x (𝔣 6) = x * (x ^ 4 + 4 * x ^ 2 + 3) := by simp; ring
  have hl₁ : aeval x (𝔩 1) = x := by simp
  have hl₂ : aeval x (𝔩 2) = x ^ 2 + 2 := by simp [map_ofNat]; ring
  have hl₃ : aeval x (𝔩 3) = x ^ 3 + 3 * x := by simp [map_ofNat]; ring
  constructor
  · have h := (tsum_lucasPoly_odd_pow_odd_index hx (k := 1) (by decide) 1).1 (by decide)
    have hM1 : 𝔐[1] = 1 := by decide
    simp only [hM1, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Finset.Icc_self, Finset.sum_singleton] at h
    convert h using 1
    · refine tsum_congr fun n => ?_
      have h6 : (2 * (n + 1) + 1) * (2 * 1 + 1 - 2 * 0) = 6 * (n + 1) + 3 := by omega
      have h2 : (2 * (n + 1) + 1) * (2 * 1 + 1 - 2 * 1) = 2 * (n + 1) + 1 := by omega
      rw [h6, h2]
      norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right,
        Nat.choose_one_right, one_pow, mul_one, one_mul, hf₁, hl₁, hl₃]
      ring
    · norm_num only [Nat.reduceMul, Nat.reduceAdd, hl₂]
  · have h := (tsum_lucasPoly_odd_pow_odd_index hx (k := 2) (by decide) 1).2 (by decide)
    have hM2 : 𝔐[2] = 1 := by decide
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    simp only [hM2, hIcc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
    rw [show (∑' n : ℕ, (x * (x ^ 4 + 4 * x ^ 2 + 3) * aeval x (𝔣 (6 * (n + 1) + 3)) -
          3 * x * aeval x (𝔣 (2 * (n + 1) + 1))) /
          (aeval x (𝔩 (2 * (n + 1) + 1)) ^ 2 - x ^ 2 * (x ^ 2 + 4)) ^ 3) =
        (∑' n : ℕ, (((2 * 1 + 1).choose 0 : ℝ) * (-1) ^ 0 *
            aeval x (𝔣 ((2 * (n + 1) + 1) * (2 * 1 + 1 - 2 * 0))) *
              aeval x (𝔣 (2 * (2 * 1 + 1 - 2 * 0))) +
          ((2 * 1 + 1).choose 1 : ℝ) * (-1) ^ 1 *
            aeval x (𝔣 ((2 * (n + 1) + 1) * (2 * 1 + 1 - 2 * 1))) *
              aeval x (𝔣 (2 * (2 * 1 + 1 - 2 * 1)))) /
          (aeval x (𝔩 (2 * (n + 1) + 1)) ^ 2 - (x ^ 2 + 4) * aeval x (𝔣 2) ^ 2) ^ (2 * 1 + 1))
      by
        refine tsum_congr fun n => ?_
        have h6 : (2 * (n + 1) + 1) * (2 * 1 + 1 - 2 * 0) = 6 * (n + 1) + 3 := by omega
        have h2 : (2 * (n + 1) + 1) * (2 * 1 + 1 - 2 * 1) = 2 * (n + 1) + 1 := by omega
        rw [h6, h2]
        norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right,
          Nat.choose_one_right, pow_zero, pow_one, mul_one, one_mul, hf₂, hf₆]
        ring]
    rw [h]
    norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hl₁, hl₃]
    have hx3 : x ^ 2 + 3 ≠ 0 := by positivity
    have hx4 : x ^ 2 + 4 ≠ 0 := by positivity
    have hfac : x ^ 3 + 3 * x = x * (x ^ 2 + 3) := by ring
    rw [hfac, mul_pow]
    field_simp [hx.ne', hx3, hx4]

/-- **Cubic-denominator series for even-index Fibonacci numbers.** Let $F_n$ be the Fibonacci
numbers ($F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_{n+1} + F_n$) and $L_n$ the Lucas numbers. Then, as
series of real numbers,
$$
\sum_{n \ge 1} \frac{4F_{6n} + 3F_{2n}}{(F_{2n}^2 + 1)^3} = 5
\quad\text{and}\quad
\sum_{n \ge 2} \frac{8L_{6n} - 3L_{2n}}{(F_{2n}^2 - 1)^3} = \frac{140}{27}.
$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.4 (`fq-2024-linzhou02172024-cor-4.4`). -/
public theorem tsum_fib_cube_even_index :
    ∑' n : ℕ, (4 * (Nat.fib (6 * (n + 1)) : ℝ) + 3 * (Nat.fib (2 * (n + 1)) : ℝ)) /
        ((Nat.fib (2 * (n + 1)) : ℝ) ^ 2 + 1) ^ 3 = 5 ∧
      ∑' n : ℕ, (8 * (lucasNumber (6 * (n + 2)) : ℝ) - 3 * (lucasNumber (2 * (n + 2)) : ℝ)) /
          ((Nat.fib (2 * (n + 2)) : ℝ) ^ 2 - 1) ^ 3 = 140 / 27 := by
  obtain ⟨h1, h2⟩ := tsum_fibPoly_cube_even_index (x := 1) one_pos
  simp only [aeval_fibPoly_one, aeval_lucasPoly_one] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Cubic series over even-indexed Lucas numbers.** Let $F_n$ and $L_n$ denote the Fibonacci and
Lucas numbers, given by $F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = 1$ and the recurrence
$z_{n+2} = z_{n+1} + z_n$ for both. Then
$$\sum_{n=1}^{\infty} \frac{4L_{6n} - 3L_{2n}}{(L_{2n}^2 - 5)^3} = 1$$
and
$$\sum_{n=2}^{\infty} \frac{8F_{6n} + 3F_{2n}}{(L_{2n}^2 + 5)^3} = \frac{74}{9261}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.6 (`fq-2024-linzhou02172024-cor-4.6`). -/
public theorem tsum_lucas_cube_even_index :
    ∑' n : ℕ, (4 * (lucasNumber (6 * (n + 1)) : ℝ) - 3 * (lucasNumber (2 * (n + 1)) : ℝ)) /
        ((lucasNumber (2 * (n + 1)) : ℝ) ^ 2 - 5) ^ 3 = 1 ∧
      ∑' n : ℕ, (8 * (Nat.fib (6 * (n + 2)) : ℝ) + 3 * (Nat.fib (2 * (n + 2)) : ℝ)) /
          ((lucasNumber (2 * (n + 2)) : ℝ) ^ 2 + 5) ^ 3 = 74 / 9261 := by
  obtain ⟨h1, h2⟩ := tsum_lucasPoly_cube_even_index (x := 1) one_pos
  simp only [aeval_fibPoly_one, aeval_lucasPoly_one] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Cubic-denominator series for odd-index Fibonacci numbers.** Let $F_n$ be the Fibonacci
numbers ($F_0 = 0$, $F_1 = 1$, $F_{n+2} = F_{n+1} + F_n$) and $L_n$ the Lucas numbers. Then, as
series of real numbers,
$$
\sum_{n \ge 1} \frac{4F_{6n+3} - 3F_{2n+1}}{(F_{2n+1}^2 - 1)^3} = 5
\quad\text{and}\quad
\sum_{n \ge 1} \frac{8L_{6n+3} + 3L_{2n+1}}{(F_{2n+1}^2 + 1)^3} = \frac{45}{8}.
$$

These are the case $x = 1$ of Corollary 4.7. The extracted record of the source prints the lower
limit of the second series as $n = 2$; with that limit the sum would be
$45/8 - 124/25 = 133/200$.

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.8 (`fq-2024-linzhou02172024-cor-4.8`). -/
public theorem tsum_fib_cube_odd_index :
    ∑' n : ℕ, (4 * (Nat.fib (6 * (n + 1) + 3) : ℝ) - 3 * (Nat.fib (2 * (n + 1) + 1) : ℝ)) /
        ((Nat.fib (2 * (n + 1) + 1) : ℝ) ^ 2 - 1) ^ 3 = 5 ∧
      ∑' n : ℕ, (8 * (lucasNumber (6 * (n + 1) + 3) : ℝ) +
          3 * (lucasNumber (2 * (n + 1) + 1) : ℝ)) /
          ((Nat.fib (2 * (n + 1) + 1) : ℝ) ^ 2 + 1) ^ 3 = 45 / 8 := by
  obtain ⟨h1, h2⟩ := tsum_fibPoly_cube_odd_index (x := 1) one_pos
  simp only [aeval_fibPoly_one, aeval_lucasPoly_one] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- **Cubic series over odd-indexed Lucas numbers.** Let $F_n$ and $L_n$ denote the Fibonacci and
Lucas numbers, given by $F_0 = 0$, $F_1 = 1$, $L_0 = 2$, $L_1 = 1$ and the recurrence
$z_{n+2} = z_{n+1} + z_n$ for both. Then
$$\sum_{n=1}^{\infty} \frac{4L_{6n+3} + 3L_{2n+1}}{(L_{2n+1}^2 + 5)^3} = \frac{1}{27}$$
and
$$\sum_{n=1}^{\infty} \frac{8F_{6n+3} - 3F_{2n+1}}{(L_{2n+1}^2 - 5)^3} = \frac{13}{64}.$$

Source: Yinqi Lin and Bo Zhou, *Infinite Sums Involving Powers of Gibonacci Polynomials*,
The Fibonacci Quarterly 62 (2024), Article linzhou02172024,
Corollary 4.10 (`fq-2024-linzhou02172024-cor-4.10`). -/
public theorem tsum_lucas_cube_odd_index :
    ∑' n : ℕ, (4 * (lucasNumber (6 * (n + 1) + 3) : ℝ) + 3 * (lucasNumber (2 * (n + 1) + 1) : ℝ)) /
        ((lucasNumber (2 * (n + 1) + 1) : ℝ) ^ 2 + 5) ^ 3 = 1 / 27 ∧
      ∑' n : ℕ, (8 * (Nat.fib (6 * (n + 1) + 3) : ℝ) - 3 * (Nat.fib (2 * (n + 1) + 1) : ℝ)) /
          ((lucasNumber (2 * (n + 1) + 1) : ℝ) ^ 2 - 5) ^ 3 = 13 / 64 := by
  obtain ⟨h1, h2⟩ := tsum_lucasPoly_cube_odd_index (x := 1) one_pos
  simp only [aeval_fibPoly_one, aeval_lucasPoly_one, add_assoc] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end

end MetaMathlibExt
