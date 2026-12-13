/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosinePowerAreaRecurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CosinePowerAreaDoubleFactorial
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.CotangentLimit
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.HalfPeriodSineSumEven

/-!
# Limiting areas between cosine powers and odd-frequency alternating integral sums

Proves the three remaining results from Dombrowski and Dresden, *Areas Between Cosines* (JIS 2025,
Article 25.2.3):

* `MetaMathlibExt.tendsto_cosPowArea_of_odd` (Theorem 1): binomial-sum limit of
  `∫_0^π |cos^n x - cos^n (k x)| dx` for odd `n`.
* `MetaMathlibExt.tendsto_cosPowArea_of_even` (Theorem 2): binomial-sum limit for even `n`
  (`n ≡ 2 (mod 4)` and `n ≡ 0 (mod 4)`).
* `MetaMathlibExt.tendsto_sum_integral_cos_sub_cos_odd_even` (Lemma 10): alternating integral sums
  of `cos (q x) - cos (q k x)` for even `q` and odd `k = 2m + 1`.

Theorems 1 and 2 follow cleanly from the two-step recurrence `cosPowArea_limit_recursion` and the
base limits at `n = 1, 2` from `tendsto_cosPowArea_doubleFactorial`, via the elementary binomial
cancellation identity
`(N + 2)^2 C(N + 2, k + 1) - 4 (N + 2)(N + 1) C(N, k) = (N - 2k)^2 C(N + 2, k + 1)`.
Lemma 10 telescopes the primitive at the even-modulus grids `2m` and `2(m + 1)` and applies the
even-modulus half-period sine sum (Lemma 5) and cotangent limit (Lemma 8).
-/

open Real Filter Topology

namespace MetaMathlibExt

/-! ### Part 1: Binomial identities and Theorems 1 & 2 -/

section BinomialLimits

private lemma choose_step_nat (N k : ℕ) (hk : k ≤ N) :
    (N + 2) * (N + 1) * N.choose k = (k + 1) * (N + 1 - k) * (N + 2).choose (k + 1) := by
  have h1 : (N + 1) * N.choose k = (N + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq N k
  have h2 : (N + 2) * (N + 1).choose (N - k) = (N + 2).choose (N - k + 1) * (N - k + 1) :=
    Nat.add_one_mul_choose_eq (N + 1) (N - k)
  have hs1 : (N + 1).choose (N - k) = (N + 1).choose (k + 1) := by
    rw [show N - k = (N + 1) - (k + 1) by omega]
    exact Nat.choose_symm (by omega)
  have hs2 : (N + 2).choose (N - k + 1) = (N + 2).choose (k + 1) := by
    rw [show N - k + 1 = (N + 2) - (k + 1) by omega]
    exact Nat.choose_symm (by omega)
  rw [hs1, hs2] at h2
  calc (N + 2) * (N + 1) * N.choose k
      = (N + 2) * ((N + 1) * N.choose k) := by ring
    _ = (N + 2) * ((N + 1).choose (k + 1) * (k + 1)) := by rw [h1]
    _ = ((N + 2) * (N + 1).choose (k + 1)) * (k + 1) := by ring
    _ = ((N + 2).choose (k + 1) * (N - k + 1)) * (k + 1) := by rw [h2]
    _ = (k + 1) * (N + 1 - k) * (N + 2).choose (k + 1) := by
        rw [show N - k + 1 = N + 1 - k by omega]; ring

private lemma choose_step_div (N k : ℕ) (hk : 2 * k < N) :
    ((N + 2).choose (k + 1) : ℝ) / ((N : ℝ) - 2 * k) ^ 2 =
      4 * (((N : ℝ) + 1) / ((N : ℝ) + 2)) * ((N.choose k : ℝ) / ((N : ℝ) - 2 * k) ^ 2) +
        ((N + 2).choose (k + 1) : ℝ) / ((N : ℝ) + 2) ^ 2 := by
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hden : (N : ℝ) - 2 * k ≠ 0 := by
    have : (2 * k : ℝ) < (N : ℝ) := by exact_mod_cast hk
    linarith
  have hnat : (((N + 2) * (N + 1) * N.choose k : ℕ) : ℝ) =
      (((k + 1) * (N + 1 - k) * (N + 2).choose (k + 1) : ℕ) : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (choose_step_nat N k (by omega))
  push_cast [Nat.cast_sub (show k ≤ N + 1 by omega)] at hnat
  field_simp [hN2, hden]
  linear_combination -4 * hnat

private lemma sum_choose_lower_half_odd (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (2 * m + 1).choose j = 2 ^ (2 * m) := by
  have hfull : ∑ j ∈ Finset.range (2 * m + 2), (2 * m + 1).choose j = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hsplit : ∑ j ∈ Finset.range (2 * m + 2), (2 * m + 1).choose j =
      (∑ j ∈ Finset.range (m + 1), (2 * m + 1).choose j) +
      ∑ j ∈ Finset.range (m + 1), (2 * m + 1).choose (m + 1 + j) := by
    rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, Finset.sum_range_add]
  have hsym : ∑ j ∈ Finset.range (m + 1), (2 * m + 1).choose (m + 1 + j) =
      ∑ j ∈ Finset.range (m + 1), (2 * m + 1).choose j := by
    refine Finset.sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨m - j, Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj; simp only [Finset.mem_range] at hj
      rw [show m - j = (2 * m + 1) - (m + 1 + j) by omega]
      exact (Nat.choose_symm (by omega)).symm
  rw [hsplit, hsym, ← two_mul, pow_succ'] at hfull
  omega

private lemma sum_choose_even_filter (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => i % 2 = 0), (2 * M).choose i =
      2 ^ (2 * M - 1) ∧
    ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => i % 2 ≠ 0), (2 * M).choose i =
      2 ^ (2 * M - 1) := by
  let S₀ : ℕ := ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => i % 2 = 0), (2 * M).choose i
  let S₁ : ℕ := ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => i % 2 ≠ 0), (2 * M).choose i
  have hadd : S₀ + S₁ = 2 ^ (2 * M) := by
    dsimp only [S₀, S₁]
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Nat.sum_range_choose (2 * M)
  have halt : (S₀ : ℤ) - (S₁ : ℤ) = 0 := by
    have hbin : ((-1 : ℤ) + 1) ^ (2 * M) =
        ∑ i ∈ Finset.range (2 * M + 1), (-1 : ℤ) ^ i * 1 ^ (2 * M - i) * ((2 * M).choose i : ℤ) :=
      add_pow (-1 : ℤ) 1 (2 * M)
    rw [neg_add_cancel, zero_pow (by omega : 2 * M ≠ 0)] at hbin
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * M + 1))
      (fun i => i % 2 = 0)] at hbin
    have h0 : ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => i % 2 = 0),
        (-1 : ℤ) ^ i * 1 ^ (2 * M - i) * ((2 * M).choose i : ℤ) = (S₀ : ℤ) := by
      simp only [S₀, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hev : Even i := Nat.even_iff.2 (Finset.mem_filter.1 hi).2
      rw [hev.neg_one_pow, one_pow, one_mul, one_mul]
    have h1 : ∑ i ∈ (Finset.range (2 * M + 1)).filter (fun i => ¬ i % 2 = 0),
        (-1 : ℤ) ^ i * 1 ^ (2 * M - i) * ((2 * M).choose i : ℤ) = -(S₁ : ℤ) := by
      simp only [S₁, Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i % 2 ≠ 0 := (Finset.mem_filter.1 hi).2
      have hodd : Odd i := Nat.odd_iff.2 (by omega)
      rw [hodd.neg_one_pow, one_pow, mul_one, neg_one_mul]
    rw [h0, h1] at hbin
    linarith
  have heq : S₀ = S₁ := by omega
  have hpow : 2 ^ (2 * M) = 2 * 2 ^ (2 * M - 1) := by
    conv_lhs => rw [show 2 * M = (2 * M - 1) + 1 by omega, pow_succ']
  exact ⟨by omega, by omega⟩

private lemma sum_choose_lower_half_parity (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ (Finset.range M).filter (fun i => i % 2 ≠ M % 2), (2 * M).choose i =
      2 ^ (2 * M - 2) := by
  let A_full := (Finset.range (2 * M + 1)).filter (fun i => i % 2 ≠ M % 2)
  have hfull : ∑ i ∈ A_full, (2 * M).choose i = 2 ^ (2 * M - 1) := by
    obtain ⟨h0, h1⟩ := sum_choose_even_filter M hM
    rcases Nat.mod_two_eq_zero_or_one M with hm | hm
    · convert h1 using 2; ext i; simp [A_full, hm]
    · convert h0 using 2; ext i; simp [A_full, hm]
  have hsplit := (Finset.sum_filter_add_sum_filter_not A_full (fun i => i < M)
    (fun i => (2 * M).choose i)).symm
  rw [hfull] at hsplit
  have hlo : A_full.filter (fun i => i < M) =
      (Finset.range M).filter (fun i => i % 2 ≠ M % 2) := by
    ext i; simp only [A_full, Finset.mem_filter, Finset.mem_range]; omega
  have hhi : ∑ i ∈ A_full.filter (fun i => ¬ i < M), (2 * M).choose i =
      ∑ i ∈ (Finset.range M).filter (fun i => i % 2 ≠ M % 2), (2 * M).choose i := by
    refine (Finset.sum_bij (fun i _ => 2 * M - i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, A_full] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega
    · intro j hj
      simp only [A_full, Finset.mem_filter, Finset.mem_range] at hj
      have hjne : j ≠ M := by intro h; subst h; exact hj.1.2 rfl
      exact ⟨2 * M - j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact (Nat.choose_symm (by omega)).symm
  rw [hlo, hhi, ← two_mul] at hsplit
  have hpow : 2 ^ (2 * M - 1) = 2 * 2 ^ (2 * M - 2) := by
    conv_lhs => rw [show 2 * M - 1 = (2 * M - 2) + 1 by omega, pow_succ']
  omega

private noncomputable def oddBinomLim (m : ℕ) : ℝ :=
  8 / (2 ^ (2 * m) * π) *
    ∑ j ∈ Finset.range (m + 1), ((2 * m + 1).choose j : ℝ) / ((2 * m + 1 : ℝ) - 2 * j) ^ 2

private lemma oddBinomLim_succ (m : ℕ) :
    oddBinomLim (m + 1) =
      ((2 * m + 3 : ℝ) - 1) / (2 * m + 3 : ℝ) * oddBinomLim m +
        8 / ((2 * m + 3 : ℝ) ^ 2 * π) := by
  have hden : (2 * m + 3 : ℝ) ≠ 0 := by positivity
  have hsum :
      ∑ j ∈ Finset.range (m + 2),
          ((2 * m + 3).choose j : ℝ) / ((2 * m + 3 : ℝ) - 2 * j) ^ 2 =
        4 * (((2 * m + 1 : ℝ) + 1) / ((2 * m + 1 : ℝ) + 2)) *
          (∑ k ∈ Finset.range (m + 1),
            ((2 * m + 1).choose k : ℝ) / ((2 * m + 1 : ℝ) - 2 * k) ^ 2) +
          (∑ j ∈ Finset.range (m + 2), ((2 * m + 3).choose j : ℝ)) / (2 * m + 3 : ℝ) ^ 2 := by
    have htail :
        ∑ k ∈ Finset.range (m + 1),
            ((2 * m + 3).choose (k + 1) : ℝ) /
              ((2 * m + 3 : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 =
          4 * (((2 * m + 1 : ℝ) + 1) / ((2 * m + 1 : ℝ) + 2)) *
            (∑ k ∈ Finset.range (m + 1),
              ((2 * m + 1).choose k : ℝ) / ((2 * m + 1 : ℝ) - 2 * k) ^ 2) +
          (∑ k ∈ Finset.range (m + 1), ((2 * m + 3).choose (k + 1) : ℝ)) /
            (2 * m + 3 : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : 2 * k < 2 * m + 1 := by simp only [Finset.mem_range] at hk; omega
      have hstep := choose_step_div (2 * m + 1) k hk'
      convert hstep using 2 <;> push_cast <;> ring
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ' (fun j => ((2 * m + 3).choose j : ℝ)), add_div]
    rw [htail]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    ring
  have hhalf : ∑ j ∈ Finset.range (m + 2), ((2 * m + 3).choose j : ℝ) = (2 : ℝ) ^ (2 * m + 2) := by
    have h := sum_choose_lower_half_odd (m + 1)
    have hcast : ((∑ j ∈ Finset.range (m + 2), (2 * m + 3).choose j : ℕ) : ℝ) =
        ((2 ^ (2 * m + 2) : ℕ) : ℝ) := congrArg (Nat.cast : ℕ → ℝ) h
    simpa [Nat.cast_sum] using hcast
  rw [oddBinomLim, oddBinomLim]
  have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  have hsum_lhs :
      ∑ j ∈ Finset.range (m + 1 + 1),
          ((2 * (m + 1) + 1).choose j : ℝ) / ((2 * ((m + 1 : ℕ) : ℝ) + 1) - 2 * j) ^ 2 =
        ∑ j ∈ Finset.range (m + 2),
          ((2 * m + 3).choose j : ℝ) / ((2 * m + 3 : ℝ) - 2 * j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hidx]; push_cast; ring_nf
  have hpow : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
  rw [hsum_lhs, hsum, hhalf, hpow]
  have h2m : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have h2m2 : (2 : ℝ) ^ (2 * m + 2) = 4 * (2 : ℝ) ^ (2 * m) := by rw [pow_add]; ring
  rw [h2m2]
  field_simp [pi_ne_zero, hden, h2m]
  ring

private noncomputable def evenBinomLim (r : ℕ) : ℝ :=
  16 / (2 ^ (2 * r) * π) *
    ∑ i ∈ (Finset.range r).filter (fun i => i % 2 ≠ r % 2),
      ((2 * r).choose i : ℝ) / ((r : ℝ) - i) ^ 2

private lemma evenBinomLim_succ (r : ℕ) (hr : 1 ≤ r) :
    evenBinomLim (r + 1) =
      ((2 * r + 2 : ℝ) - 1) / (2 * r + 2 : ℝ) * evenBinomLim r +
        16 / ((2 * r + 2 : ℝ) ^ 2 * π) := by
  have hden : (2 * r + 2 : ℝ) ≠ 0 := by positivity
  let S_next := (Finset.range (r + 1)).filter (fun i => i % 2 ≠ (r + 1) % 2)
  let S_prev := (Finset.range r).filter (fun k => k % 2 ≠ r % 2)
  have hsum :
      ∑ i ∈ S_next, ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2 =
        4 * (((2 * r : ℝ) + 1) / ((2 * r : ℝ) + 2)) *
          (∑ k ∈ S_prev, ((2 * r).choose k : ℝ) / ((r : ℝ) - k) ^ 2) +
        4 * (∑ i ∈ S_next, ((2 * r + 2).choose i : ℝ)) / (2 * r + 2 : ℝ) ^ 2 := by
    have hsplit : ∑ i ∈ S_next, ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2 =
        (∑ i ∈ S_next.filter (fun i => i = 0),
          ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2) +
        ∑ i ∈ S_next.filter (fun i => ¬ i = 0),
          ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not S_next (fun i => i = 0) _).symm
    have hsplit_c : ∑ i ∈ S_next, ((2 * r + 2).choose i : ℝ) =
        (∑ i ∈ S_next.filter (fun i => i = 0), ((2 * r + 2).choose i : ℝ)) +
        ∑ i ∈ S_next.filter (fun i => ¬ i = 0), ((2 * r + 2).choose i : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not S_next (fun i => i = 0) _).symm
    have hzero :
        ∑ i ∈ S_next.filter (fun i => i = 0),
          ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2 =
        4 * (∑ i ∈ S_next.filter (fun i => i = 0), ((2 * r + 2).choose i : ℝ)) /
          (2 * r + 2 : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i = 0 := (Finset.mem_filter.1 hi).2
      subst hi0
      push_cast
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden, hr1]
      ring
    have hpos :
        ∑ i ∈ S_next.filter (fun i => ¬ i = 0),
          ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2 =
        4 * (((2 * r : ℝ) + 1) / ((2 * r : ℝ) + 2)) *
          (∑ k ∈ S_prev, ((2 * r).choose k : ℝ) / ((r : ℝ) - k) ^ 2) +
        4 * (∑ i ∈ S_next.filter (fun i => ¬ i = 0), ((2 * r + 2).choose i : ℝ)) /
          (2 * r + 2 : ℝ) ^ 2 := by
      have hbij :
          ∑ i ∈ S_next.filter (fun i => ¬ i = 0),
            ((2 * r + 2).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2 =
          ∑ k ∈ S_prev,
            ((2 * r + 2).choose (k + 1) : ℝ) / (((r + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 := by
        refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
        · intro k hk
          simp only [S_prev, S_next, Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro i hi
          simp only [S_next, S_prev, Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      have hbij_c :
          ∑ i ∈ S_next.filter (fun i => ¬ i = 0), ((2 * r + 2).choose i : ℝ) =
          ∑ k ∈ S_prev, ((2 * r + 2).choose (k + 1) : ℝ) := by
        refine (Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_).symm
        · intro k hk
          simp only [S_prev, S_next, Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro i hi
          simp only [S_next, S_prev, Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hbij, hbij_c, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < r := (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
      have hstep := choose_step_div (2 * r) k (by omega)
      have hrk : (r : ℝ) - k ≠ 0 := by
        have : (k : ℝ) < r := by exact_mod_cast hk'
        linarith
      have h4 := congrArg (4 * ·) hstep
      have hrew1 : 4 * (((2 * r + 2).choose (k + 1) : ℝ) / (((2 * r : ℕ) : ℝ) - 2 * k) ^ 2) =
          ((2 * r + 2).choose (k + 1) : ℝ) / (((r + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2 := by
        push_cast; field_simp [hrk]; ring
      have hrew2 : 4 * (4 * ((((2 * r : ℕ) : ℝ) + 1) / (((2 * r : ℕ) : ℝ) + 2)) *
            (((2 * r).choose k : ℝ) / (((2 * r : ℕ) : ℝ) - 2 * k) ^ 2) +
            ((2 * r + 2).choose (k + 1) : ℝ) / (((2 * r : ℕ) : ℝ) + 2) ^ 2) =
          4 * (((2 * r : ℝ) + 1) / ((2 * r : ℝ) + 2)) *
            (((2 * r).choose k : ℝ) / ((r : ℝ) - k) ^ 2) +
          4 * ((2 * r + 2).choose (k + 1) : ℝ) / (2 * r + 2 : ℝ) ^ 2 := by
        push_cast; field_simp [hrk, hden]; ring
      rw [← hrew1, ← hrew2]
      exact h4
    rw [hsplit, hzero, hpos, hsplit_c]
    ring
  have hhalf : ∑ i ∈ S_next, ((2 * r + 2).choose i : ℝ) = (2 : ℝ) ^ (2 * r) := by
    have h := sum_choose_lower_half_parity (r + 1) (by omega)
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, show 2 * r + 2 - 2 = 2 * r by omega] at h
    have hcast := congrArg (Nat.cast : ℕ → ℝ) h
    simpa [S_next, Nat.cast_sum] using hcast
  rw [evenBinomLim, evenBinomLim]
  have h2r : (2 : ℝ) ^ (2 * r) ≠ 0 := by positivity
  change 16 / ((2 : ℝ) ^ (2 * (r + 1)) * π) *
      (∑ i ∈ S_next, ((2 * (r + 1)).choose i : ℝ) / (((r + 1 : ℕ) : ℝ) - i) ^ 2) = _
  rw [show 2 * (r + 1) = 2 * r + 2 by omega]
  rw [hsum, hhalf, show (2 : ℝ) ^ (2 * r + 2) = 4 * (2 : ℝ) ^ (2 * r) by rw [pow_add]; ring]
  field_simp [pi_ne_zero, hden, h2r]
  ring

private lemma tendsto_cosPowArea_oddBinomLim (m : ℕ) :
    Tendsto (fun k => cosPowArea (2 * m + 1) k) atTop (𝓝 (oddBinomLim m)) := by
  induction m with
  | zero =>
    have hbase := (tendsto_cosPowArea_doubleFactorial 1).1 (by decide)
    convert hbase using 2
    simp [oddBinomLim]
  | succ m ih =>
    obtain ⟨L, L', hL, hL', hrec⟩ := cosPowArea_limit_recursion (n := 2 * m + 3) (by omega)
    have hL'_eq : L' = oddBinomLim m := tendsto_nhds_unique hL' (by simpa using ih)
    have hodd : Odd (2 * m + 3) := ⟨m + 1, by omega⟩
    rw [hL'_eq, ite_eq_left hodd] at hrec
    have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [hidx, oddBinomLim_succ]
    convert hL using 2
    rw [hrec]
    push_cast
    ring

private lemma tendsto_cosPowArea_evenBinomLim (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun k => cosPowArea (2 * r) k) atTop (𝓝 (evenBinomLim r)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction t with
  | zero =>
    have hbase := (tendsto_cosPowArea_doubleFactorial 2).2 (by decide) (by decide)
    have hfilt : (Finset.range (0 + 1)).filter (fun i => i % 2 ≠ (0 + 1) % 2) = {0} := by decide
    convert hbase using 2
    rw [evenBinomLim, hfilt]
    norm_num [Nat.doubleFactorial, Nat.factorial_succ]
    ring
  | succ t ih =>
    have ih' := ih (by omega)
    obtain ⟨L, L', hL, hL', hrec⟩ :=
      cosPowArea_limit_recursion (n := 2 * (t + 1) + 2) (by omega)
    have hL'_eq : L' = evenBinomLim (t + 1) := tendsto_nhds_unique hL' (by simpa using ih')
    have hne : ¬ Odd (2 * (t + 1) + 2) := Nat.not_odd_iff_even.2 ⟨t + 2, by omega⟩
    rw [hL'_eq, ite_eq_right hne] at hrec
    have hidx : 2 * (t + 1 + 1) = 2 * (t + 1) + 2 := by omega
    rw [hidx, evenBinomLim_succ (t + 1) (by omega)]
    convert hL using 2
    rw [hrec]
    push_cast
    ring

end BinomialLimits

@[expose] public section

/-- **Area between $\cos^n x$ and $\cos^n(kx)$ in the limit, odd $n$.** Let $n$ be an odd natural
number. As $k \to \infty$ through the natural numbers, the area
$\int_0^\pi |\cos^n x - \cos^n(kx)|\,dx$ between $\cos^n x$ and $\cos^n(kx)$ on $[0, \pi]$
converges to
$$\frac{8}{2^{n-1}\pi} \sum_{j=0}^{(n-1)/2} \frac{\binom{n}{j}}{(n-2j)^2}.$$

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Theorem 1
(`jis-2025-25.2.3-thm-1`). -/
public theorem tendsto_cosPowArea_of_odd {n : ℕ} (hn : Odd n) :
    Tendsto (fun k => cosPowArea n k) atTop
      (𝓝 (8 / (2 ^ (n - 1) * π) *
        ∑ j ∈ Finset.range ((n - 1) / 2 + 1), (n.choose j : ℝ) / ((n : ℝ) - 2 * j) ^ 2)) := by
  obtain ⟨m, rfl⟩ := hn
  have h := tendsto_cosPowArea_oddBinomLim m
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega]
  simpa only [oddBinomLim, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h

/-- **Limiting area between even cosine powers.** For natural numbers $n$ and $k$, let
$A_n(k) = \int_0^\pi |\cos^n x - \cos^n(kx)|\,dx$. As $k \to \infty$ through the natural numbers:
if $n \equiv 2 \pmod 4$, then
$$A_n(k) \to \frac{16}{2^n \pi} \sum_{j=0}^{(n-2)/4} \frac{\binom{n}{2j}}{(n/2 - 2j)^2},$$
and if $n \equiv 0 \pmod 4$, then
$$A_n(k) \to \frac{16}{2^n \pi} \sum_{j=0}^{(n-4)/4} \frac{\binom{n}{2j+1}}{(n/2 - 2j - 1)^2}.$$
For $n = 0$ the right-hand side is $0$, as is $A_0(k)$ for every $k$, so no positivity hypothesis
is needed.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Theorem 2
(`jis-2025-25.2.3-thm-2`). -/
public theorem tendsto_cosPowArea_of_even (n : ℕ) :
    (n % 4 = 2 → Tendsto (fun k => cosPowArea n k) atTop
      (𝓝 (16 / (2 ^ n * π) * ∑ j ∈ Finset.range ((n - 2) / 4 + 1),
        (n.choose (2 * j) : ℝ) / ((n : ℝ) / 2 - 2 * j) ^ 2))) ∧
    (n % 4 = 0 → Tendsto (fun k => cosPowArea n k) atTop
      (𝓝 (16 / (2 ^ n * π) * ∑ j ∈ Finset.range ((n - 4) / 4 + 1),
        (n.choose (2 * j + 1) : ℝ) / ((n : ℝ) / 2 - (2 * j + 1)) ^ 2))) := by
  constructor
  · intro hmod
    obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 2 := ⟨n / 4, by omega⟩
    have h := tendsto_cosPowArea_evenBinomLim (2 * t + 1) (by omega)
    rw [show 2 * (2 * t + 1) = 4 * t + 2 by omega] at h
    convert h using 2
    rw [evenBinomLim, show 2 * (2 * t + 1) = 4 * t + 2 by omega,
      show (4 * t + 2 - 2) / 4 = t by omega]
    congr 1
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro j₁ _ j₂ _ heq; omega
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 2, Finset.mem_range.2 (by omega), by omega⟩
    · intro j _
      push_cast; congr 2; ring
  · intro hmod
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [cosPowArea]
    · obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 4 := ⟨n / 4 - 1, by omega⟩
      have h := tendsto_cosPowArea_evenBinomLim (2 * t + 2) (by omega)
      rw [show 2 * (2 * t + 2) = 4 * t + 4 by omega] at h
      convert h using 2
      rw [evenBinomLim, show 2 * (2 * t + 2) = 4 * t + 4 by omega,
        show (4 * t + 4 - 4) / 4 = t by omega]
      congr 1
      refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j₁ _ j₂ _ heq; omega
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨(i - 1) / 2, Finset.mem_range.2 (by omega), by omega⟩
      · intro j _
        push_cast; congr 2; ring

end

/-! ### Part 2: Lemma 10 (even `q`, odd `k = 2m + 1`) -/

section OddEvenIntegralLimit

private noncomputable def primOddEven (q k x : ℝ) : ℝ :=
  sin (q * x) / q - sin (q * k * x) / (q * k)

private lemma integral_cos_sub_eq_prim {q k : ℝ} (hq : q ≠ 0) (hk : k ≠ 0) (a b : ℝ) :
    (∫ x in a..b, (cos (q * x) - cos (q * k * x))) = primOddEven q k b - primOddEven q k a := by
  have hcos (c x : ℝ) (hc : c ≠ 0) :
      HasDerivAt (fun t : ℝ => sin (c * t) / c) (cos (c * x)) x := by
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hc] using
      (((hasDerivAt_id x).const_mul c).sin.div_const c)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hcos q x hq).sub (hcos (q * k) x (mul_ne_zero hq hk)))
    ((by fun_prop : Continuous (fun x : ℝ => cos (q * x) - cos (q * k * x))).intervalIntegrable a b)

private lemma prim_succ_grid (r l : ℕ) {k : ℝ} (hk : k ≠ 0) (hp : k + 1 ≠ 0) :
    primOddEven (2 * r) k (l * π / (k + 1)) =
      (1 / (2 * r)) * (1 / k + 1) * sin (r * l * 2 * π / (k + 1)) := by
  have hphase : 2 * (r : ℝ) * k * (l * π / (k + 1)) =
      -(r * l * 2 * π / (k + 1)) + ((r * l : ℕ) : ℝ) * (2 * π) := by
    push_cast; field_simp; ring
  rw [primOddEven, hphase, sin_add_nat_mul_two_pi, sin_neg,
    show 2 * (r : ℝ) * (l * π / (k + 1)) = r * l * 2 * π / (k + 1) by ring]
  simp only [div_eq_mul_inv]
  field_simp
  ring

private lemma prim_pred_grid (r l : ℕ) {k : ℝ} (hk : k ≠ 0) (hm : k - 1 ≠ 0) :
    primOddEven (2 * r) k (l * π / (k - 1)) =
      (1 / (2 * r)) * (1 - 1 / k) * sin (r * l * 2 * π / (k - 1)) := by
  have hphase : 2 * (r : ℝ) * k * (l * π / (k - 1)) =
      r * l * 2 * π / (k - 1) + ((r * l : ℕ) : ℝ) * (2 * π) := by
    push_cast; field_simp; ring
  rw [primOddEven, hphase, sin_add_nat_mul_two_pi,
    show 2 * (r : ℝ) * (l * π / (k - 1)) = r * l * 2 * π / (k - 1) by ring]
  simp only [div_eq_mul_inv]
  field_simp

private lemma sum_alt_endpoints (A B : ℕ → ℝ) (n : ℕ) :
    (∑ l ∈ Finset.Icc 1 (n + 1), (A l - B (l - 1) - (B l - A l))) =
      2 * (∑ l ∈ Finset.Icc 1 (n + 1), A l) -
      2 * (∑ l ∈ Finset.Icc 1 n, B l) - B 0 - B (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (b := n + 1) (by omega) (fun l => A l - B (l - 1) - (B l - A l)),
      ih, Finset.sum_Icc_succ_top (b := n + 1) (by omega) A,
      Finset.sum_Icc_succ_top (b := n) (by omega) B]
    simp only [Nat.add_sub_cancel]
    ring

private lemma alt_sum_odd_even_eq (r m : ℕ) (hr : r ≠ 0) (hm : 1 ≤ m) :
    let k : ℝ := 2 * m + 1
    (∑ l ∈ Finset.Icc 1 m,
      ((∫ x in (((l : ℝ) - 1) * π / (k - 1))..((l : ℝ) * π / (k + 1)),
          (cos ((2 * r : ℝ) * x) - cos ((2 * r : ℝ) * k * x))) -
        ∫ x in ((l : ℝ) * π / (k + 1))..((l : ℝ) * π / (k - 1)),
          (cos ((2 * r : ℝ) * x) - cos ((2 * r : ℝ) * k * x)))) =
      if Even r then 0
      else (1 / (r : ℝ)) * ((1 / k - 1) * cot (r * π / (k - 1)) +
        (1 / k + 1) * cot (r * π / (k + 1))) := by
  intro k
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have h2r : (2 * r : ℝ) ≠ 0 := by positivity
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hkm : k - 1 = (2 * m : ℝ) := by dsimp [k]; ring
  have hkp : k + 1 = (2 * (m + 1) : ℝ) := by dsimp [k]; ring
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hpred : k - 1 ≠ 0 := by rw [hkm]; positivity
  have hsucc : k + 1 ≠ 0 := by rw [hkp]; positivity
  let A (l : ℕ) := primOddEven (2 * r) k (l * π / (k + 1))
  let B (l : ℕ) := primOddEven (2 * r) k (l * π / (k - 1))
  have htel_step :
      (∑ l ∈ Finset.Icc 1 m,
        ((∫ x in (((l : ℝ) - 1) * π / (k - 1))..((l : ℝ) * π / (k + 1)),
            (cos ((2 * r : ℝ) * x) - cos ((2 * r : ℝ) * k * x))) -
          ∫ x in ((l : ℝ) * π / (k + 1))..((l : ℝ) * π / (k - 1)),
            (cos ((2 * r : ℝ) * x) - cos ((2 * r : ℝ) * k * x)))) =
        ∑ l ∈ Finset.Icc 1 m, (A l - B (l - 1) - (B l - A l)) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_cos_sub_eq_prim h2r hk, integral_cos_sub_eq_prim h2r hk]
    dsimp [A, B]
    rw [Nat.cast_sub (Finset.mem_Icc.1 hl).1, Nat.cast_one]
  rw [htel_step]
  have htel := sum_alt_endpoints A B (m - 1)
  rw [Nat.sub_add_cancel hm] at htel
  have hB0 : B 0 = 0 := by simp [B, primOddEven]
  have hBm : B m = 0 := by
    dsimp [B]
    rw [prim_pred_grid r m hk hpred, hkm,
      show (r : ℝ) * m * 2 * π / (2 * m) = r * π by field_simp, sin_nat_mul_pi, mul_zero]
  have hsum_even (n : ℕ) (hn : 0 < n) :
      (∑ l ∈ Finset.Icc 1 n, sin (r * l * 2 * π / (2 * n : ℝ))) =
        if Even r then 0 else cot (r * π / (2 * n : ℝ)) := by
    simpa only [show (2 * n) / 2 = n by omega, Nat.cast_mul, Nat.cast_ofNat] using
      sum_sin_two_pi_mul_div_of_even (N := 2 * n) (by omega) (even_two_mul n) r
  have hA : ∑ l ∈ Finset.Icc 1 m, A l =
      (1 / (2 * r)) * (1 / k + 1) * (if Even r then 0 else cot (r * π / (k + 1))) := by
    have hlast : (r : ℝ) * ((m : ℝ) + 1) * 2 * π / (2 * ((m : ℝ) + 1)) = (r : ℝ) * π := by
      field_simp
    have hS : ∑ l ∈ Finset.Icc 1 m, sin (r * l * 2 * π / (k + 1)) =
        if Even r then 0 else cot (r * π / (k + 1)) := by
      rw [hkp]
      calc ∑ l ∈ Finset.Icc 1 m, sin (r * l * 2 * π / (2 * (m + 1) : ℝ))
          = ∑ l ∈ Finset.Icc 1 (m + 1), sin (r * l * 2 * π / (2 * (m + 1) : ℝ)) := by
            rw [Finset.sum_Icc_succ_top (by omega)]
            simp only [Nat.cast_add, Nat.cast_one, hlast, sin_nat_mul_pi, add_zero]
        _ = _ := by simpa only [Nat.cast_add, Nat.cast_one] using hsum_even (m + 1) (by omega)
    rw [← hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => prim_succ_grid r l hk hsucc
  have hB : ∑ l ∈ Finset.Icc 1 (m - 1), B l =
      (1 / (2 * r)) * (1 - 1 / k) * (if Even r then 0 else cot (r * π / (k - 1))) := by
    have hlast : (r : ℝ) * (m : ℝ) * 2 * π / (2 * (m : ℝ)) = (r : ℝ) * π := by field_simp
    have hS : ∑ l ∈ Finset.Icc 1 (m - 1), sin (r * l * 2 * π / (k - 1)) =
        if Even r then 0 else cot (r * π / (k - 1)) := by
      rw [hkm]
      calc ∑ l ∈ Finset.Icc 1 (m - 1), sin (r * l * 2 * π / (2 * m : ℝ))
          = ∑ l ∈ Finset.Icc 1 m, sin (r * l * 2 * π / (2 * m : ℝ)) := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega]
            rw [Finset.sum_Icc_succ_top (by omega), show m - 1 + 1 = m by omega,
              hlast, sin_nat_mul_pi, add_zero]
        _ = _ := hsum_even m (by omega)
    rw [← hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => prim_pred_grid r l hk hpred
  rw [htel, hA, hB, hB0, hBm]
  split_ifs
  · ring
  · field_simp [hrR, hk]; ring

end OddEvenIntegralLimit

@[expose] public section

/-- **Alternating integral sums of $\cos qx - \cos qkx$ for even $q$ and odd $k$.** Let $q$ be an
even natural number, for each natural number $m$ put $k = 2m + 1$, and let
$f(x) = \cos(qx) - \cos(qkx)$. Then, as $m \to \infty$,
$$\sum_{\ell=1}^{m} \left(\int_{(\ell-1)\pi/(k-1)}^{\ell\pi/(k+1)} f(x)\,dx -
\int_{\ell\pi/(k+1)}^{\ell\pi/(k-1)} f(x)\,dx\right)$$
tends to $0$ if $q \equiv 0 \pmod 4$ and to $16/(q^2\pi)$ if $q \equiv 2 \pmod 4$.

Source: Muhammad Adam Dombrowski and Gregory Dresden, *Areas Between Cosines*,
Journal of Integer Sequences 28 (2025), Article 25.2.3, Lemma 10
(`jis-2025-25.2.3-lem-10`). -/
public theorem tendsto_sum_integral_cos_sub_cos_odd_even {q : ℕ} (hq : Even q) :
    Tendsto (fun m : ℕ => ∑ l ∈ Finset.Icc 1 m,
      ((∫ x in (((l : ℝ) - 1) * π / ((2 * m + 1 : ℝ) - 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1)),
          (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x))) -
        ∫ x in ((l : ℝ) * π / ((2 * m + 1 : ℝ) + 1))..((l : ℝ) * π / ((2 * m + 1 : ℝ) - 1)),
          (cos (q * x) - cos (q * (2 * m + 1 : ℝ) * x)))) atTop
      (𝓝 (if q % 4 = 0 then 0 else 16 / ((q : ℝ) ^ 2 * π))) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = 2 * r := by
    obtain ⟨r, hr⟩ := hq
    exact ⟨r, by omega⟩
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hparity : (2 * r) % 4 = 0 ↔ Even r := by rw [Nat.even_iff]; omega
  by_cases he : Even r
  · rw [ite_eq_left (hparity.2 he)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h := alt_sum_odd_even_eq r m hr hm
    dsimp only at h
    rw [ite_eq_left he] at h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h.symm
  · rw [ite_eq_right (mt hparity.1 he)]
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
    have hk : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_mono (fun m => show m ≤ 2 * m + 1 by omega) tendsto_id
    have hlim := ((tendsto_cot_div_pred_add_cot_div_succ
      (mul_ne_zero hrR pi_ne_zero)).comp hk).const_mul (1 / (r : ℝ))
    rw [show (1 / (r : ℝ)) * (4 / ((r : ℝ) * π)) = 16 / (((2 * r : ℕ) : ℝ) ^ 2 * π) by
      push_cast; field_simp [hrR, pi_ne_zero]; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have h := alt_sum_odd_even_eq r m hr hm
    dsimp only at h
    rw [ite_eq_right he] at h
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using h.symm

end

end MetaMathlibExt
