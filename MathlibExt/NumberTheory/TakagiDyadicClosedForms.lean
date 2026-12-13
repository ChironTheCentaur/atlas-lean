/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.Analysis.SpecialFunctions.TakagiFunction
public import MathlibExt.NumberTheory.Digits.BinaryDigitSum
public import MathlibExt.NumberTheory.TakagiDNodeDyadicValue
public import MathlibExt.NumberTheory.TakagiDyadicDigitWeights
public import MathlibExt.NumberTheory.TakagiDyadicIdentities
public import MathlibExt.NumberTheory.TakagiDyadicSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed forms for dyadic Takagi values, D-node counts, and cumulative binary digit sums

We prove the five remaining identities from Laura Monroe, *Takagi Function Identities on Dyadic
Rationals*, Journal of Integer Sequences 27 (2024), Article 24.2.7:

* Lemma 18 (`dcDNodes_two_pow_succ_sub`): reflection symmetry of D-node counts across `3 · 2^(k-1)`;
* Theorem 22 (`dcDNodes_eq_sum_digit_weight`): binary-digit weight formulas for `dcDNodes n`;
* Theorem 26 (`takagi_dyadic_succ`): consecutive Takagi values at dyadic rationals;
* Corollary 31 (`sum_hammingWeight_range_eq_takagi_dcDNodes`): cumulative Hamming weight via the
  Takagi function and D-node count;
* Corollary 30 (`sum_hammingWeight_range_eq_trollope`): Trollope's formula via the Takagi function.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- **Symmetry of the D-node counts.** For all natural numbers $k$ and $r$ with $r \le 2^k$,
$\delta(2^{k+1} - r) = \delta(2^k + r)$, where $\delta(n)$ denotes the number of D-nodes in the
divide-and-conquer tree on $n$ leaves.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Lemma 18 (`jis-2024-24.2.7-lem-18`). -/
public theorem dcDNodes_two_pow_succ_sub (k r : ℕ) (hr : r ≤ 2 ^ k) :
    dcDNodes (2 ^ (k + 1) - r) = dcDNodes (2 ^ k + r) := by
  induction k generalizing r with
  | zero =>
    have hr' : r ≤ 1 := by simpa using hr
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      simp [dcDNodes_one, dcDNodes_small.1]
  | succ k ih =>
    have hpow : 0 < (2 : ℕ) ^ k := Nat.two_pow_pos k
    have hr' : r ≤ 2 * 2 ^ k := by simpa [pow_succ'] using hr
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
      have ht : t ≤ 2 ^ k := by omega
      have hpos1 : 0 < 2 ^ (k + 1) - t := by rw [pow_succ']; omega
      have hpos2 : 0 < 2 ^ k + t := by omega
      rw [show 2 ^ (k + 1 + 1) - 2 * t = 2 * (2 ^ (k + 1) - t) by rw [pow_succ']; omega,
        show 2 ^ (k + 1) + 2 * t = 2 * (2 ^ k + t) by rw [pow_succ']; omega,
        dcDNodes_two_mul hpos1, dcDNodes_two_mul hpos2, ih t ht]
    · obtain ⟨t, rfl⟩ : ∃ t, r = 2 * t + 1 := ⟨r / 2, by omega⟩
      have ht1 : t + 1 ≤ 2 ^ k := by omega
      have ht : t ≤ 2 ^ k := by omega
      have hpos1 : 0 < 2 ^ (k + 1) - (t + 1) := by rw [pow_succ']; omega
      have hpos2 : 0 < 2 ^ k + t := by omega
      rw [show 2 ^ (k + 1 + 1) - (2 * t + 1) = 2 * (2 ^ (k + 1) - (t + 1)) + 1 by
            rw [pow_succ']; omega,
        show 2 ^ (k + 1) + (2 * t + 1) = 2 * (2 ^ k + t) + 1 by rw [pow_succ']; omega,
        dcDNodes_two_mul_add_one hpos1, dcDNodes_two_mul_add_one hpos2,
        show 2 ^ (k + 1) - (t + 1) + 1 = 2 ^ (k + 1) - t by rw [pow_succ']; omega,
        show 2 ^ k + t + 1 = 2 ^ k + (t + 1) by omega,
        ih (t + 1) ht1, ih t ht]
      omega

/-- **Binary-digit formula for the divide-and-conquer D-node count.** Let $\delta$ be the
divide-and-conquer D-node count and let $s_1(m)$ be the number of ones in the binary expansion
of $m$. For every integer $n > 0$, let $k = \lfloor \log_2 n \rfloor$ and let $n_j$ be the binary
digit of $n$ at $2^j$. Then
$$\delta(n) = \sum_{i=0}^{k-1} 2^i n_i \Big(k - i - 2 \sum_{j=i}^{k} n_j + 4\Big),$$
and also
$$\delta(n) = \sum_{i=0}^{k-1} 2^i n_i \Big(k - i - 2\, s_1(\lfloor n / 2^i \rfloor) + 4\Big).$$

The printed inner sum $\sum_{j=i}^k n_i$ is read as $\sum_{j=i}^k n_j$.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Theorem 22 (`jis-2024-24.2.7-thm-22`). -/
public theorem dcDNodes_eq_sum_digit_weight (n : ℕ) (hn : 0 < n) :
    (dcDNodes n : ℤ) =
        ∑ i ∈ range (Nat.log 2 n),
          2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℤ) *
            ((Nat.log 2 n : ℤ) - i - 2 * ∑ j ∈ Icc i (Nat.log 2 n), ((n / 2 ^ j % 2 : ℕ) : ℤ) + 4) ∧
      (dcDNodes n : ℤ) =
        ∑ i ∈ range (Nat.log 2 n),
          2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℤ) *
            ((Nat.log 2 n : ℤ) - i - 2 * (Nat.digits 2 (n / 2 ^ i)).sum + 4) := by
  let k : ℕ := Nat.log 2 n
  let r : ℕ := n - 2 ^ k
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hr : r < 2 ^ k := by dsimp only [r]; rw [pow_succ'] at hhi; omega
  have hnr : 2 ^ k + r = n := by dsimp only [r]; omega
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have htak := takagi_dyadic_eq_dcDNodes_div k r hr.le
  obtain ⟨h1, h2⟩ := takagi_dyadic_eq_sum_digit_weight k r hr
  have h1R : (dcDNodes n : ℝ) =
      ∑ i ∈ range k, 2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℝ) *
        ((k : ℝ) - i - 2 * ∑ j ∈ Icc i k, ((n / 2 ^ j % 2 : ℕ) : ℝ) + 4) := by
    have heq := htak.symm.trans h1
    rw [hnr, div_left_inj₀ hpow] at heq
    exact heq
  have h2R : (dcDNodes n : ℝ) =
      ∑ i ∈ range k, 2 ^ i * ((n / 2 ^ i % 2 : ℕ) : ℝ) *
        ((k : ℝ) - i - 2 * (Nat.digits 2 (n / 2 ^ i)).sum + 4) := by
    have heq := htak.symm.trans h2
    rw [hnr, div_left_inj₀ hpow] at heq
    exact heq
  refine ⟨Int.cast_injective (α := ℝ) ?_, Int.cast_injective (α := ℝ) ?_⟩
  · simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add,
      Int.cast_natCast, Int.cast_ofNat]
    exact h1R
  · simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add,
      Int.cast_natCast, Int.cast_ofNat]
    exact h2R

/-- **Consecutive Takagi values at dyadic rationals.** Let $k$ and $r$ be natural numbers with
$r < 2^k$ and put $n = 2^k + r$. Write $\tau(m, k-1)$ for the Takagi value of the dyadic
presentation $m/2^k$, and $s_1(n)$ for the number of ones in the binary expansion of $n$. Then
$\tau(r+1, k-1) = \tau(r, k-1) + (k - 2 s_1(n) + 2)/2^k$.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Theorem 26 (`jis-2024-24.2.7-thm-26`). -/
public theorem takagi_dyadic_succ (k r : ℕ) (hr : r < 2 ^ k) :
    takagiNewdef (r + 1) ((k : ℤ) - 1) =
      takagiNewdef r ((k : ℤ) - 1) +
        ((k : ℝ) - 2 * (Nat.digits 2 (2 ^ k + r)).sum + 2) / 2 ^ k := by
  have h := hammingWeight_eq_takagi_diff k r hr
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hpow] at h ⊢
  linarith

private lemma dcDNodes_two_pow_eq_zero (k : ℕ) : dcDNodes (2 ^ k) = 0 := by
  induction k with
  | zero => simpa using dcDNodes_one
  | succ k ih => rw [pow_succ', dcDNodes_two_mul (Nat.two_pow_pos k), ih, mul_zero]

private lemma sum_range_sub_succ (f : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ range r, (f i - f (i + 1)) = f 0 - f r := by
  induction r with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

/-- **Cumulative binary digit sums via the Takagi function.** For a natural number $m$, write
$s_1(m)$ for the sum of the binary digits of $m$ and $S_1(m) = \sum_{i=0}^{m-1} s_1(i)$. Let
$k$ and $r$ be natural numbers with $r < 2^k$, and put $n = 2^k + r$ and $x = r / 2^k$. Write
$\tau(x)$ for the Takagi value of the dyadic presentation $r / 2^k$, and $\delta(n)$ for the
number of $D$-nodes of the divide-and-conquer tree on $n$ leaves, given by $\delta(1) = 0$,
$\delta(2m) = 2 \delta(m)$ and $\delta(2m + 1) = \delta(m) + \delta(m + 1) + 1$ for $m \ge 1$.
Then $S_1(n) = (nk + 2^k (2x - \tau(x)))/2$, $S_1(n) = (nk + 2r - 2^k \tau(x))/2$ and
$S_1(n) = (nk + 2r - \delta(n))/2$.

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Corollary 31 (`jis-2024-24.2.7-cor-31`). -/
public theorem sum_hammingWeight_range_eq_takagi_dcDNodes (k r : ℕ) (hr : r < 2 ^ k) :
    ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (((2 ^ k + r : ℕ) : ℝ) * k +
          2 ^ k * (2 * ((r : ℝ) / 2 ^ k) - takagiNewdef r ((k : ℤ) - 1))) / 2 ∧
      ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (((2 ^ k + r : ℕ) : ℝ) * k + 2 * r - 2 ^ k * takagiNewdef r ((k : ℤ) - 1)) / 2 ∧
      ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (((2 ^ k + r : ℕ) : ℝ) * k + 2 * r - dcDNodes (2 ^ k + r)) / 2 := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hbase : ((∑ i ∈ range (2 ^ k), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      (2 : ℝ) ^ k * k / 2 := by
    have hnat := two_mul_sum_hammingWeight_range_two_pow k
    have hreal : (2 : ℝ) * ((∑ i ∈ range (2 ^ k), (Nat.digits 2 i).sum : ℕ) : ℝ) =
        (2 : ℝ) ^ k * k := by exact_mod_cast hnat
    linarith
  have h0 : takagiNewdef 0 ((k : ℤ) - 1) = 0 := by
    have h := takagi_dyadic_eq_dcDNodes_div k 0 (Nat.zero_le _)
    rw [add_zero, dcDNodes_two_pow_eq_zero] at h
    simpa using h
  have htail : ((∑ i ∈ range r, (Nat.digits 2 (2 ^ k + i)).sum : ℕ) : ℝ) =
      (r : ℝ) * ((k : ℝ) + 2) / 2 - (2 : ℝ) ^ k / 2 * takagiNewdef r ((k : ℤ) - 1) := by
    rw [Nat.cast_sum]
    have hcongr : (∑ i ∈ range r, ((Nat.digits 2 (2 ^ k + i)).sum : ℝ)) =
        ∑ i ∈ range r, (2 ^ k / 2 *
            (takagiNewdef i ((k : ℤ) - 1) - takagiNewdef (i + 1) ((k : ℤ) - 1)) +
          ((k : ℝ) + 2) / 2) := by
      refine sum_congr rfl fun i hi => ?_
      exact hammingWeight_eq_takagi_diff k i ((mem_range.mp hi).trans hr)
    rw [hcongr, sum_add_distrib, ← mul_sum,
      sum_range_sub_succ (fun i => takagiNewdef i ((k : ℤ) - 1)) r, h0, sum_const,
      card_range, nsmul_eq_mul]
    ring
  have hmid : ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      (((2 ^ k + r : ℕ) : ℝ) * k + 2 * r - 2 ^ k * takagiNewdef r ((k : ℤ) - 1)) / 2 := by
    rw [sum_range_add, Nat.cast_add, hbase, htail]
    push_cast
    ring
  have hd : (2 : ℝ) ^ k * takagiNewdef r ((k : ℤ) - 1) = (dcDNodes (2 ^ k + r) : ℝ) := by
    rw [takagi_dyadic_eq_dcDNodes_div k r hr.le]
    field_simp [hpow]
  refine ⟨?_, hmid, ?_⟩
  · rw [hmid]; field_simp [hpow]; ring
  · rw [hmid, hd]

/-- **Trollope's formula via the Takagi function.** For a natural number $m$, write $s_1(m)$ for
the sum of the binary digits of $m$ and $S_1(m) = \sum_{i=0}^{m-1} s_1(i)$. Let $k$ and $r$ be
natural numbers with $r < 2^k$, and put $n = 2^k + r$ and $x = r / 2^k$. Write $\tau(x)$ for
the Takagi value of the dyadic presentation $r / 2^k$. Then

$$S_1(n) = \frac{n \log_2 n}{2} + 2^{k-1} \left(2x - \tau(x) - (1 + x) \log_2 (1 + x)\right).$$

Source: Laura Monroe, *Takagi Function Identities on Dyadic Rationals*, Journal of Integer
Sequences 27 (2024), Article 24.2.7, Corollary 30 (`jis-2024-24.2.7-cor-30`). -/
public theorem sum_hammingWeight_range_eq_trollope (k r : ℕ) (hr : r < 2 ^ k) :
    ((∑ i ∈ range (2 ^ k + r), (Nat.digits 2 i).sum : ℕ) : ℝ) =
      ((2 ^ k + r : ℕ) : ℝ) * Real.logb 2 ((2 ^ k + r : ℕ) : ℝ) / 2 +
        2 ^ k / 2 *
          (2 * ((r : ℝ) / 2 ^ k) - takagiNewdef r ((k : ℤ) - 1) -
            (1 + (r : ℝ) / 2 ^ k) * Real.logb 2 (1 + (r : ℝ) / 2 ^ k)) := by
  have h1 := (sum_hammingWeight_range_eq_takagi_dcDNodes k r hr).1
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hfac : ((2 ^ k + r : ℕ) : ℝ) = (2 : ℝ) ^ k * (1 + (r : ℝ) / 2 ^ k) := by
    push_cast
    field_simp [hpow]
  have hlog : Real.logb 2 ((2 ^ k + r : ℕ) : ℝ) =
      (k : ℝ) + Real.logb 2 (1 + (r : ℝ) / 2 ^ k) := by
    rw [hfac, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [h1, hlog, hfac]
  ring

end

end MetaMathlibExt
