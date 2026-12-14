/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import MathlibExt.Combinatorics.Enumerative.BinomialHarmonicStirling
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicRecurrence
public import MathlibExt.Combinatorics.Enumerative.CentralBinomHarmonicSums
public import MathlibExt.Combinatorics.Enumerative.RStirlingSecond
public import MathlibExt.Combinatorics.Enumerative.StirlingSecondExpDeriv
public import MathlibExt.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of central binomial coefficients with harmonic and odd harmonic numbers

Proves all ten remaining statements from Kunle Adegoke and Robert Frontczak,
*Three Classes of Combinatorial Sums Involving Central Binomial Coefficients and Harmonic
Numbers*, INTEGERS 26 (2026), Article A109 (arXiv 2505.09636).
-/

namespace MetaMathlibExt

open Finset

namespace centralBinomHarmonicSumsClosed

/-! ### Odd-harmonic and even-index harmonic recurrences -/

private def weight (k : ℕ) : ℚ := (k.centralBinom : ℚ) / 4 ^ k

private theorem weight_succ_mul (k : ℕ) :
    (2 * (k : ℚ) + 1) * weight k = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) := by
  have h : ((k : ℚ) + 1) * (k + 1).centralBinom = 2 * (2 * (k : ℚ) + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [weight, pow_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  linear_combination -2 * h

private def boundaryO (k : ℕ) : ℚ := weight k * ((2 * (k : ℚ) + 1) * oddHarmonic k + 1)

private theorem boundaryO_eq_next (k : ℕ) :
    boundaryO k = 2 * ((k + 1 : ℕ) : ℚ) * weight (k + 1) * oddHarmonic (k + 1) := by
  have hodd : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  unfold boundaryO
  rw [oddHarmonic_succ, mul_add, ← weight_succ_mul k]
  field_simp

private theorem boundaryO_succ_sub (k : ℕ) :
    boundaryO (k + 1) - boundaryO k = weight (k + 1) * (oddHarmonic (k + 1) + 1) := by
  rw [boundaryO_eq_next k]
  unfold boundaryO
  push_cast
  ring

private theorem oddHarmonicSum_zero_exp (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n = weight n * ((2 * n + 1) * oddHarmonic n - 2 * n) := by
  induction n with
  | zero => norm_num [centralBinomPowSum_zero, weight]
  | succ n ih =>
    have hodd : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    rw [centralBinomPowSum_succ, ih]
    simp only [pow_zero, mul_one]
    change weight n * ((2 * (n : ℚ) + 1) * oddHarmonic n - 2 * n) +
        weight (n + 1) * oddHarmonic (n + 1) =
      weight (n + 1) * ((2 * ((n + 1 : ℕ) : ℚ) + 1) * oddHarmonic (n + 1) -
        2 * ((n + 1 : ℕ) : ℚ))
    have hw := weight_succ_mul n
    have ho := oddHarmonic_succ n
    push_cast at hw ⊢
    have hwn : weight n = 2 * ((n : ℚ) + 1) * weight (n + 1) / (2 * n + 1) := by
      rw [eq_div_iff hodd, mul_comm]
      exact hw
    rw [hwn, ho]
    field_simp
    ring

private theorem weighted_boundaryO_succ_sub (r k : ℕ) :
    let x : ℚ := (k + 1 : ℕ)
    ((x ^ r + 2 * x * (x ^ r - (x - 1) ^ r)) * oddHarmonic (k + 1) + x ^ r) * weight (k + 1) =
      x ^ r * boundaryO (k + 1) - (k : ℚ) ^ r * boundaryO k := by
  dsimp only
  have hx : ((k + 1 : ℕ) : ℚ) - 1 = (k : ℚ) := by push_cast; ring
  rw [hx, boundaryO_eq_next k]
  unfold boundaryO
  push_cast
  ring

private theorem weighted_telescopeO (n r : ℕ) (hr : 1 ≤ r) :
    (∑ k ∈ range (n + 1),
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * oddHarmonic k +
        (k : ℚ) ^ r) * weight k) =
      (n : ℚ) ^ r * boundaryO n := by
  induction n with
  | zero =>
    have hr₀ : r ≠ 0 := by omega
    simp [weight, zero_pow hr₀]
  | succ n ih =>
    rw [sum_range_succ, ih, weighted_boundaryO_succ_sub]
    ring

private theorem harmonicKernel (x : ℚ) (r : ℕ) (hr : 1 ≤ r) :
    x ^ r + 2 * x * (x ^ r - (x - 1) ^ r) = (2 * (r : ℚ) + 1) * x ^ r -
      2 * ∑ j ∈ Icc 1 (r - 1), (r.choose (j + 1) : ℚ) * (-1) ^ (j + 1) * x ^ (r - j) := by
  cases r with
  | zero => omega
  | succ r =>
    let f : ℕ → ℚ := fun j => ((r + 1).choose j : ℚ) * (-1) ^ j * x ^ (r + 1 - j)
    have hex : (x - 1) ^ (r + 1) = ∑ j ∈ range (r + 1 + 1), f j := by
      rw [show x - 1 = -1 + x by ring, add_pow]
      exact sum_congr rfl fun j _ => by dsimp [f]; ring
    rw [hex, sum_range_succ' f, sum_range_succ' (fun j => f (j + 1))]
    have hIcc : Icc 1 r = Ico 1 (r + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    have htail : x * (∑ j ∈ range r, f (j + 1 + 1)) =
        ∑ j ∈ Icc 1 r, ((r + 1).choose (j + 1) : ℚ) * (-1) ^ (j + 1) * x ^ (r + 1 - j) := by
      rw [hIcc, sum_Ico_eq_sum_range, mul_sum, Nat.add_sub_cancel]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      dsimp [f]
      rw [show j + 1 + 1 = 1 + j + 1 by omega,
        show r + 1 - (1 + j) = (r + 1 - (1 + j + 1)) + 1 by omega,
        pow_succ x (r + 1 - (1 + j + 1))]
      ring
    simp only [show r.succ - 1 = r from Nat.succ_sub_one r, Nat.cast_succ]
    rw [← htail]
    simp only [f, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
      Nat.add_sub_cancel, pow_zero, pow_one, Nat.cast_one, Nat.cast_add, one_mul, mul_one]
    ring

private theorem sum_weighted_pow (a : ℕ → ℚ) (n : ℕ) (s : Finset ℕ) (b : ℕ → ℚ) (e : ℕ → ℕ) :
    (∑ k ∈ range (n + 1), weight k * ((∑ j ∈ s, b j * (k : ℚ) ^ e j) * a k)) =
      ∑ j ∈ s, b j * centralBinomPowSum a (e j) n := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  simp only [centralBinomPowSum, weight, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

private theorem centralBinomPowSum_harmonic_two_mul_eq (r n : ℕ) :
    centralBinomPowSum (fun k => harmonic (2 * k)) r n =
      centralBinomPowSum oddHarmonic r n + centralBinomPowSum harmonic r n / 2 := by
  simp only [centralBinomPowSum, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have ho := oddHarmonic_eq_harmonic k
  rw [ho]
  ring

/-! ### r-Stirling expansion and differentiation helpers -/

private theorem rStirlingSecond_self (n : ℕ) : rStirlingSecond n n n = 1 := by
  simpa using rStirlingSecond_add_self 0 n

private theorem rStirlingSecond_rec (r j v : ℕ) :
    rStirlingSecond (r + 1 + v) (j + 1 + v) v =
      v * rStirlingSecond (r + v) (j + 1 + v) v +
        rStirlingSecond (r + (v + 1)) (j + (v + 1)) (v + 1) := by
  suffices h : (rStirlingSecond (r + 1 + v) (j + 1 + v) v : ℝ) =
      (v : ℝ) * rStirlingSecond (r + v) (j + 1 + v) v +
        rStirlingSecond (r + (v + 1)) (j + (v + 1)) (v + 1) by
    exact_mod_cast h
  have hne : ((-1 : ℝ) ^ (j + 1) * ((j + 1).factorial : ℝ)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    exact_mod_cast Nat.factorial_ne_zero (j + 1)
  apply mul_left_cancel₀ hne
  rw [← (iteratedDeriv_one_sub_exp_pow (j + 1) (r + 1) v).2.2]
  have h1 := (iteratedDeriv_one_sub_exp_pow (j + 1) r v).2.2
  have h2 := (iteratedDeriv_one_sub_exp_pow j r (v + 1)).2.2
  have hsplit :
      ∑ p ∈ range (j + 1 + 1), (-1 : ℝ) ^ p * ((j + 1).choose p : ℝ) * ((v + p : ℕ) : ℝ) ^ (r + 1) =
        (v : ℝ) * ∑ p ∈ range (j + 1 + 1),
            (-1 : ℝ) ^ p * ((j + 1).choose p : ℝ) * ((v + p : ℕ) : ℝ) ^ r +
          ∑ p ∈ range (j + 1 + 1),
            (-1 : ℝ) ^ p * ((j + 1).choose p : ℝ) * (p : ℝ) * ((v + p : ℕ) : ℝ) ^ r := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [pow_succ ((v + p : ℕ) : ℝ) r]
    push_cast
    ring
  have hshift :
      ∑ p ∈ range (j + 1 + 1),
          (-1 : ℝ) ^ p * ((j + 1).choose p : ℝ) * (p : ℝ) * ((v + p : ℕ) : ℝ) ^ r =
        -((j + 1 : ℝ) * ∑ q ∈ range (j + 1),
          (-1 : ℝ) ^ q * (j.choose q : ℝ) * ((v + 1 + q : ℕ) : ℝ) ^ r) := by
    rw [sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    have hch : ((j + 1).choose (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) =
        ((j + 1 : ℕ) : ℝ) * (j.choose q : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq j q).symm
    rw [pow_succ (-1 : ℝ) q, show v + (q + 1) = v + 1 + q by omega]
    push_cast at hch ⊢
    linear_combination ((-1 : ℝ) ^ q * (-1) * ((v : ℝ) + 1 + q) ^ r) * hch
  rw [hsplit, hshift, h1, h2, Nat.factorial_succ j, pow_succ (-1 : ℝ) j]
  push_cast
  ring

private theorem rStirlingSecond_eq_zero_of_lt {r j v : ℕ} (h : r < j) :
    rStirlingSecond (r + v) (j + v) v = 0 := by
  rw [rStirlingSecond_add_add]
  refine sum_eq_zero fun i _ => ?_
  rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : r - i < j), mul_zero, zero_mul]

private theorem pow_eq_sum_rStirling_choose (n r k : ℕ) (hk : k ≤ n) :
    (k : ℂ) ^ r = ∑ j ∈ range (n + 1),
      (-1 : ℂ) ^ j * (j.factorial : ℂ) * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) *
        ((n - k).choose j : ℂ) := by
  induction r with
  | zero =>
    rw [pow_zero, sum_eq_single 0]
    · simp [rStirlingSecond_self]
    · intro j hj hj0
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have h0 : rStirlingSecond (0 + (n - j)) (j + (n - j)) (n - j) = 0 :=
        rStirlingSecond_eq_zero_of_lt (by omega : 0 < j)
      rw [Nat.add_sub_of_le hjn, zero_add] at h0
      simp [h0]
    · simp
  | succ r ih =>
    rw [pow_succ', ih, mul_sum]
    have hterm (j : ℕ) (hj : j ≤ n) :
        (k : ℂ) * ((n - k).choose j : ℂ) =
          ((n - j : ℕ) : ℂ) * ((n - k).choose j : ℂ) -
            ((j + 1 : ℕ) : ℂ) * ((n - k).choose (j + 1) : ℂ) := by
      by_cases hjk : j ≤ n - k
      · have hch : ((n - k).choose (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) =
            ((n - k).choose j : ℂ) * (((n - k) - j : ℕ) : ℂ) := by
          exact_mod_cast Nat.choose_succ_right_eq (n - k) j
        have hsub : (((n - k) - j : ℕ) : ℂ) = ((n - j : ℕ) : ℂ) - (k : ℂ) := by
          rw [Nat.cast_sub hjk, Nat.cast_sub hk, Nat.cast_sub hj]
          ring
        rw [hsub] at hch
        linear_combination hch
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - k < j),
          Nat.choose_eq_zero_of_lt (by omega : n - k < j + 1)]
        simp
    have hsplit :
        ∑ j ∈ range (n + 1), (k : ℂ) * ((-1 : ℂ) ^ j * (j.factorial : ℂ) *
            (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) * ((n - k).choose j : ℂ)) =
          (∑ j ∈ range (n + 1), (-1 : ℂ) ^ j * (j.factorial : ℂ) *
            ((n - j : ℕ) : ℂ) * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) *
            ((n - k).choose j : ℂ)) +
          ∑ j ∈ range n, (-1 : ℂ) ^ (j + 1) * ((j + 1).factorial : ℂ) *
            (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) * ((n - k).choose (j + 1) : ℂ) := by
      have htail :
          ∑ j ∈ range (n + 1), (-1 : ℂ) ^ (j + 1) * ((j + 1).factorial : ℂ) *
              (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) * ((n - k).choose (j + 1) : ℂ) =
            ∑ j ∈ range n, (-1 : ℂ) ^ (j + 1) * ((j + 1).factorial : ℂ) *
              (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) * ((n - k).choose (j + 1) : ℂ) := by
        rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n - k < n + 1)]
        simp
      rw [← htail, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have ht := hterm j hjn
      rw [pow_succ (-1 : ℂ) j, Nat.factorial_succ j]
      push_cast at ht ⊢
      linear_combination
        ((-1 : ℂ) ^ j * (j.factorial : ℂ) * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ)) * ht
    rw [hsplit, sum_range_succ', sum_range_succ' (fun j => (-1 : ℂ) ^ j * (j.factorial : ℂ) *
      (rStirlingSecond (r + 1 + (n - j)) n (n - j) : ℂ) * ((n - k).choose j : ℂ)),
      add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hjn : j + 1 ≤ n := mem_range.mp hj
      have hrec := rStirlingSecond_rec r j (n - (j + 1))
      rw [show j + 1 + (n - (j + 1)) = n by omega,
        show n - (j + 1) + 1 = n - j by omega,
        show j + (n - j) = n by omega] at hrec
      have hrecC : (rStirlingSecond (r + 1 + (n - (j + 1))) n (n - (j + 1)) : ℂ) =
          ((n - (j + 1) : ℕ) : ℂ) * (rStirlingSecond (r + (n - (j + 1))) n (n - (j + 1)) : ℂ) +
            (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) := by
        exact_mod_cast hrec
      rw [hrecC]
      ring
    · simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
        Nat.choose_zero_right, mul_one]
      have h1 := rStirlingSecond_add_self r n
      have h2 := rStirlingSecond_add_self (r + 1) n
      rw [h1, h2]
      push_cast
      rw [pow_succ']

private theorem pow_eq_sum_rStirling_choose_min (n r k : ℕ) (hk : k ≤ n) :
    (k : ℂ) ^ r = ∑ j ∈ range (min r n + 1),
      (-1 : ℂ) ^ j * (j.factorial : ℂ) * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ) *
        ((n - k).choose j : ℂ) := by
  rw [pow_eq_sum_rStirling_choose n r k hk]
  symm
  refine sum_subset (range_mono (Nat.succ_le_succ (min_le_right r n))) fun j hj hmin => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hrj : r < j := by simp only [mem_range] at hmin; omega
  have h0 : rStirlingSecond (r + (n - j)) (j + (n - j)) (n - j) = 0 :=
    rStirlingSecond_eq_zero_of_lt hrj
  rw [Nat.add_sub_of_le hjn] at h0
  simp [h0]

private theorem choose_reflect (z : ℂ) (k : ℕ) :
    Ring.choose z k = (-1 : ℂ) ^ k * Ring.choose (-z + k - 1) k := by
  simpa only [neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one] using Ring.choose_neg (-z) k

private theorem choose_convolution_direct (z : ℂ) {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n - k).choose j : ℂ) * Ring.choose z k =
      Ring.choose ((n : ℂ) - z) (n - j) := by
  rw [← sum_range_reflect]
  have href :
      ∑ k ∈ range (n + 1),
          (-1 : ℂ) ^ (n + 1 - 1 - k) * ((n - (n + 1 - 1 - k)).choose j : ℂ) *
            Ring.choose z (n + 1 - 1 - k) =
        (-1 : ℂ) ^ n * ∑ k ∈ range (n + 1),
          (-1 : ℂ) ^ k * Ring.choose z (n - k) * (k.choose j : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
      norm_num
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn]
    calc
      (-1 : ℂ) ^ (n - k) * (k.choose j : ℂ) * Ring.choose z (n - k)
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * (k.choose j : ℂ) * Ring.choose z (n - k) := by
        rw [hsign]
      _ = _ := by ring
  rw [href]
  let m := n - j
  have hjm : j + m = n := Nat.add_sub_of_le hjn
  have hconv :
      ∑ k ∈ range (j + m + 1), (-1 : ℂ) ^ k * Ring.choose z (j + m - k) * (k.choose j : ℂ) =
        (-1 : ℂ) ^ (j + m) * Ring.choose (((j + m : ℕ) : ℂ) - z) m := by
    calc
      _ = (-1 : ℂ) ^ j * Ring.choose (-((j : ℂ) + 1) + z) m := by
        rw [Nat.add_assoc j m 1, sum_range_add, sum_eq_zero (s := range j)
          (fun k hk => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]), zero_add,
          Ring.add_choose_eq m (Commute.all _ _), Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [choose_reflect (-((j : ℂ) + 1)) k,
          show -(-((j : ℂ) + 1)) + k - 1 = ((j + k : ℕ) : ℂ) by push_cast; ring,
          Ring.choose_natCast, ← Nat.choose_symm_add, pow_add, Nat.add_sub_add_left]
        ring
      _ = _ := by
        rw [choose_reflect (-((j : ℂ) + 1) + z) m, pow_add, mul_assoc,
          show -(-((j : ℂ) + 1) + z) + m - 1 = ((j + m : ℕ) : ℂ) - z by push_cast; ring]
  rw [← hjm, hconv, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem power_rStirling_convolution (n r : ℕ) (z : ℂ) :
    ∑ k ∈ range (n + 1), ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z k =
      ∑ j ∈ range (min r n + 1),
        ((-1 : ℂ) ^ j * (j.factorial : ℂ) * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ)) *
          Ring.choose ((n : ℂ) - z) (n - j) := by
  calc
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (min r n + 1),
          ((-1 : ℂ) ^ j * (j.factorial : ℂ) * (rStirlingSecond (r + (n - j)) n (n - j) : ℂ)) *
            ((-1 : ℂ) ^ k * ((n - k).choose j : ℂ) * Ring.choose z k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [pow_eq_sum_rStirling_choose_min n r k (Nat.le_of_lt_succ (mem_range.mp hk)),
        mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) (min_le_right r n)
      rw [← mul_sum, choose_convolution_direct z hjn]

private theorem choose_hasDerivAt (k : ℕ) (t : ℂ) (ht : ∀ m : ℤ, t ≠ m) :
    HasDerivAt (fun z => Ring.choose z k)
      (Ring.choose t k * (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))) t := by
  induction k with
  | zero => simpa [Ring.choose_zero_right] using (hasDerivAt_const t (1 : ℂ))
  | succ k ih =>
    have step (z : ℂ) :
        Ring.choose z (k + 1) = Ring.choose z k * (z - k) / ((k : ℂ) + 1) := by
      apply (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero k)).mpr
      simpa [nsmul_eq_mul, Nat.choose_succ_self_right, mul_comm] using
        Ring.choose_smul_choose z (Nat.le_succ k)
    have hp (m : ℕ) : t - k ≠ -(m : ℂ) := fun h =>
      ht ((k : ℤ) - m) (by push_cast; linear_combination h)
    have htk : t - k ≠ 0 := by simpa using hp 0
    simp_rw [step]
    apply ((ih.mul ((hasDerivAt_id' t).sub_const (k : ℂ))).div_const ((k : ℂ) + 1)).congr_deriv
    rw [Complex.digamma_apply_add_one _ hp, Nat.cast_succ,
      show t - ((k : ℂ) + 1) + 1 = t - k by ring]
    field_simp
    ring

/-! ### Half-integer binomial and digamma specialization helpers -/

private theorem neg_half_ne_int (m : ℤ) : (-(1 / 2 : ℂ)) ≠ (m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
  have h2 : (-1 : ℝ) = 2 * (m : ℝ) := by linarith
  have h2z : (-1 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

private theorem pos_half_ne_int (m : ℤ) : ((1 / 2 : ℂ)) ≠ (m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
  have h2 : (1 : ℝ) = 2 * (m : ℝ) := by linarith
  have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast h2
  omega

private theorem choose_succ_left_div (z : ℂ) (m : ℕ) :
    Ring.choose (z + 1) (m + 1) = (z + 1) / ((m : ℂ) + 1) * Ring.choose z m := by
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h1 : Ring.choose (z + 1) (m + 1) =
      Ring.choose (z + 1) m * (z + 1 - m) / ((m : ℂ) + 1) := by
    apply (eq_div_iff hm).mpr
    simpa [nsmul_eq_mul, Nat.choose_succ_self_right, mul_comm] using
      Ring.choose_smul_choose (z + 1) (Nat.le_succ m)
  have h2 : Ring.choose (z + 1) (m + 1) = Ring.choose z m + Ring.choose z (m + 1) := by
    rw [Ring.choose_succ_succ, add_comm]
  have h3 : Ring.choose z (m + 1) = Ring.choose z m * (z - m) / ((m : ℂ) + 1) := by
    apply (eq_div_iff hm).mpr
    simpa [nsmul_eq_mul, Nat.choose_succ_self_right, mul_comm] using
      Ring.choose_smul_choose z (Nat.le_succ m)
  rw [h2, h3]
  field_simp
  ring

private theorem choose_neg_half (k : ℕ) :
    Ring.choose (-(1 / 2 : ℂ)) k = (-1 : ℂ) ^ k * (k.centralBinom : ℂ) / 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hstep : Ring.choose (-(1 / 2 : ℂ)) (k + 1) =
        Ring.choose (-(1 / 2 : ℂ)) k * (-(1 / 2 : ℂ) - k) / ((k : ℂ) + 1) := by
      apply (eq_div_iff hk).mpr
      simpa [nsmul_eq_mul, Nat.choose_succ_self_right, mul_comm] using
        Ring.choose_smul_choose (-(1 / 2 : ℂ)) (Nat.le_succ k)
    have hbin : ((k : ℂ) + 1) * (k + 1).centralBinom =
        2 * (2 * (k : ℂ) + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [hstep, ih, pow_succ (-1 : ℂ) k, pow_succ (4 : ℂ) k]
    field_simp
    linear_combination 2 * hbin

private theorem choose_pos_half {k : ℕ} (hk : 1 ≤ k) :
    Ring.choose (1 / 2 : ℂ) k =
      (-1 : ℂ) ^ (k - 1) * (k.centralBinom : ℂ) / (4 ^ k * (2 * (k : ℂ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm : (2 * ((m + 1 : ℕ) : ℂ) - 1) ≠ 0 := by
    have : (2 * ((m + 1 : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
    exact_mod_cast this
  have h1 : Ring.choose (1 / 2 : ℂ) (m + 1) =
      (1 / 2 : ℂ) / ((m : ℂ) + 1) * Ring.choose (-(1 / 2 : ℂ)) m := by
    have h := choose_succ_left_div (-(1 / 2 : ℂ)) m
    rwa [show (-(1 / 2 : ℂ)) + 1 = 1 / 2 by ring] at h
  have hbin : ((m : ℂ) + 1) * (m + 1).centralBinom =
      2 * (2 * (m : ℂ) + 1) * m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [h1, choose_neg_half m, Nat.add_sub_cancel, pow_succ (4 : ℂ) m]
  push_cast at hm ⊢
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  linear_combination -2 * hbin

private theorem choose_add_half (k m : ℕ) :
    Ring.choose ((k + m : ℕ) + (1 / 2 : ℂ)) m =
      (2 * ((k + m : ℕ) : ℂ) + 1) * ((k + m).centralBinom : ℂ) * ((k + m).choose k : ℂ) /
        (4 ^ m * (2 * (k : ℂ) + 1) * (k.centralBinom : ℂ)) := by
  have hk_odd : (2 * (k : ℂ) + 1) ≠ 0 := by
    have : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have hk_cb : (k.centralBinom : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.centralBinom_pos k).ne'
  induction m with
  | zero =>
    simp only [Nat.add_zero, Ring.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
      pow_zero, one_mul]
    field_simp
  | succ m ih =>
    have hstep := choose_succ_left_div ((k + m : ℕ) + (1 / 2 : ℂ)) m
    rw [show ((k + m : ℕ) : ℂ) + 1 / 2 + 1 = ((k + (m + 1) : ℕ) : ℂ) + 1 / 2 by
      push_cast; ring] at hstep
    rw [hstep, ih]
    have hbin : (((k + m : ℕ) : ℂ) + 1) * (k + m + 1).centralBinom =
        2 * (2 * ((k + m : ℕ) : ℂ) + 1) * (k + m).centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (k + m)
    have hch : (((m : ℂ) + 1)) * ((k + m + 1).choose k : ℂ) =
        (((k + m : ℕ) : ℂ) + 1) * ((k + m).choose k : ℂ) := by
      have h := Nat.choose_mul_succ_eq (k + m) k
      rw [show k + m + 1 - k = m + 1 by omega] at h
      have h' : ((k + m).choose k : ℂ) * (((k + m : ℕ) : ℂ) + 1) =
          ((k + m + 1).choose k : ℂ) * ((m : ℂ) + 1) := by
        exact_mod_cast h
      linear_combination -h'
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [show k + (m + 1) = k + m + 1 by omega, pow_succ (4 : ℂ) m]
    field_simp
    have hmul :
        (2 * ((k + m + 1 : ℕ) : ℂ) + 1) * ((m : ℂ) + 1) * (((k + m : ℕ) : ℂ) + 1) *
            ((k + m + 1).centralBinom : ℂ) * ((k + m + 1).choose k : ℂ) =
          (2 * ((k + m + 1 : ℕ) : ℂ) + 1) *
            (2 * (2 * ((k + m : ℕ) : ℂ) + 1) * (k + m).centralBinom) *
            ((((k + m : ℕ) : ℂ) + 1) * ((k + m).choose k : ℂ)) := by
      calc
        _ = (2 * ((k + m + 1 : ℕ) : ℂ) + 1) *
              ((((k + m : ℕ) : ℂ) + 1) * (k + m + 1).centralBinom) *
              (((m : ℂ) + 1) * ((k + m + 1).choose k : ℂ)) := by ring
        _ = _ := by rw [hbin, hch]
    have hkm1 : (((k + m : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (k + m)
    apply mul_left_cancel₀ hkm1
    push_cast at hmul ⊢
    linear_combination -2 * hmul

private theorem choose_sub_half (k m : ℕ) :
    Ring.choose ((k + m : ℕ) - (1 / 2 : ℂ)) m =
      ((k + m).centralBinom : ℂ) * ((k + m).choose k : ℂ) / (4 ^ m * (k.centralBinom : ℂ)) := by
  have hk_cb : (k.centralBinom : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.centralBinom_pos k).ne'
  induction m with
  | zero =>
    simp only [Nat.add_zero, Ring.choose_zero_right, Nat.choose_self, Nat.cast_one, mul_one,
      pow_zero, one_mul]
    field_simp
  | succ m ih =>
    have hstep := choose_succ_left_div ((k + m : ℕ) - (1 / 2 : ℂ)) m
    rw [show ((k + m : ℕ) : ℂ) - 1 / 2 + 1 = ((k + (m + 1) : ℕ) : ℂ) - 1 / 2 by
      push_cast; ring] at hstep
    rw [hstep, ih]
    have hbin : (((k + m : ℕ) : ℂ) + 1) * (k + m + 1).centralBinom =
        2 * (2 * ((k + m : ℕ) : ℂ) + 1) * (k + m).centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (k + m)
    have hch : (((m : ℂ) + 1)) * ((k + m + 1).choose k : ℂ) =
        (((k + m : ℕ) : ℂ) + 1) * ((k + m).choose k : ℂ) := by
      have h := Nat.choose_mul_succ_eq (k + m) k
      rw [show k + m + 1 - k = m + 1 by omega] at h
      have h' : ((k + m).choose k : ℂ) * (((k + m : ℕ) : ℂ) + 1) =
          ((k + m + 1).choose k : ℂ) * ((m : ℂ) + 1) := by
        exact_mod_cast h
      linear_combination -h'
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [show k + (m + 1) = k + m + 1 by omega, pow_succ (4 : ℂ) m]
    field_simp
    have hmul :
        ((m : ℂ) + 1) * (((k + m : ℕ) : ℂ) + 1) *
            ((k + m + 1).centralBinom : ℂ) * ((k + m + 1).choose k : ℂ) =
          (2 * (2 * ((k + m : ℕ) : ℂ) + 1) * (k + m).centralBinom) *
            ((((k + m : ℕ) : ℂ) + 1) * ((k + m).choose k : ℂ)) := by
      calc
        _ = ((((k + m : ℕ) : ℂ) + 1) * (k + m + 1).centralBinom) *
              (((m : ℂ) + 1) * ((k + m + 1).choose k : ℂ)) := by ring
        _ = _ := by rw [hbin, hch]
    have hkm1 : (((k + m : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (k + m)
    apply mul_left_cancel₀ hkm1
    push_cast at hmul ⊢
    linear_combination -2 * hmul

private theorem centralBinom_choose_identity {n k : ℕ} (hkn : k ≤ n) :
    ((2 * n + 1).choose (2 * k + 1) : ℚ) * ((n - k).centralBinom : ℚ) / (n.choose k : ℚ) =
      (2 * n + 1) * (n.centralBinom : ℚ) * (n.choose k : ℚ) /
        ((2 * k + 1) * (k.centralBinom : ℚ)) := by
  have h1 : (2 * n + 1).choose (2 * k + 1) * (2 * k + 1).factorial *
      (2 * (n - k)).factorial = (2 * n + 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * k + 1 ≤ 2 * n + 1 by omega)
    rwa [show 2 * n + 1 - (2 * k + 1) = 2 * (n - k) by omega] at this
  have h2 : (n - k).centralBinom * (n - k).factorial * (n - k).factorial =
      (2 * (n - k)).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 2 * (n - k) by omega)
    rwa [show 2 * (n - k) - (n - k) = n - k by omega] at this
  have h3 : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at this
  have h4 : k.centralBinom * k.factorial * k.factorial = (2 * k).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rwa [show 2 * k - k = k by omega] at this
  have h5 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkn
  have h1q : ((2 * n + 1).choose (2 * k + 1) : ℚ) * ((2 * k + 1) * (2 * k).factorial) *
      (2 * (n - k)).factorial = (2 * n + 1) * (2 * n).factorial := by
    have h1' : (2 * n + 1).choose (2 * k + 1) * ((2 * k + 1) * (2 * k).factorial) *
        (2 * (n - k)).factorial = (2 * n + 1) * (2 * n).factorial := by
      simpa [Nat.factorial_succ] using h1
    exact_mod_cast h1'
  have h2q : ((n - k).centralBinom : ℚ) * (n - k).factorial * (n - k).factorial =
      (2 * (n - k)).factorial := by exact_mod_cast h2
  have h3q : (n.centralBinom : ℚ) * n.factorial * n.factorial = (2 * n).factorial := by
    exact_mod_cast h3
  have h4q : (k.centralBinom : ℚ) * k.factorial * k.factorial = (2 * k).factorial := by
    exact_mod_cast h4
  have h5q : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast h5
  have hne_c : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hne_k : (k.centralBinom : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
  have hne_2k1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hne_fn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hne_fk : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hne_fnk : ((n - k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hne_f2nk : ((2 * (n - k)).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * (n - k))
  have hne_f2k : ((2 * k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
  rw [← h3q, ← h4q, ← h2q] at h1q
  field_simp
  have hmain :
      ((2 * n + 1).choose (2 * k + 1) : ℚ) * ((n - k).centralBinom : ℚ) * (2 * k + 1) *
          (k.centralBinom : ℚ) * (k.factorial : ℚ) ^ 2 * ((n - k).factorial : ℚ) ^ 2 =
        (2 * n + 1) * (n.centralBinom : ℚ) * (n.factorial : ℚ) ^ 2 := by
    linear_combination h1q
  have h5sq : ((n.choose k : ℚ) ^ 2) * ((k.factorial : ℚ) ^ 2) * ((n - k).factorial : ℚ) ^ 2 =
      (n.factorial : ℚ) ^ 2 := by
    linear_combination ((n.choose k : ℚ) * k.factorial * (n - k).factorial + n.factorial) * h5q
  have hmul : (k.factorial : ℚ) ^ 2 * ((n - k).factorial : ℚ) ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hmul
  linear_combination hmain - (2 * (n : ℚ) + 1) * (n.centralBinom : ℚ) * h5sq

private theorem digamma_add_half (m : ℕ) :
    Complex.digamma ((m : ℂ) + 1 / 2) - Complex.digamma (1 / 2) = 2 * (oddHarmonic m : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp (j : ℕ) : ((m : ℂ) + 1 / 2) ≠ -(j : ℂ) := fun h =>
      pos_half_ne_int (-(m : ℤ) - j) (by push_cast; linear_combination h)
    have hrec := Complex.digamma_apply_add_one ((m : ℂ) + 1 / 2) hp
    rw [Nat.cast_succ, show (m : ℂ) + 1 + 1 / 2 = (m : ℂ) + 1 / 2 + 1 by ring, hrec,
      oddHarmonic_succ m, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
    have hodd : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
      exact_mod_cast this
    have hhalf : (m : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      exact hp 0 (by simpa using h)
    have hfrac : 1 / ((m : ℂ) + 1 / 2) = 2 * (1 / (2 * (m : ℂ) + 1)) := by
      field_simp
    linear_combination ih + hfrac

private theorem digamma_half_sub (m : ℕ) :
    Complex.digamma (1 / 2) - Complex.digamma (1 / 2 - (m : ℂ)) =
      -(2 * (oddHarmonic m : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp (j : ℕ) : (1 / 2 - ((m : ℂ) + 1)) ≠ -(j : ℂ) := fun h =>
      pos_half_ne_int ((m : ℤ) + 1 - j) (by push_cast; linear_combination h)
    have hrec := Complex.digamma_apply_add_one (1 / 2 - ((m : ℂ) + 1)) hp
    rw [show 1 / 2 - ((m : ℂ) + 1) + 1 = 1 / 2 - (m : ℂ) by ring] at hrec
    rw [Nat.cast_succ, oddHarmonic_succ m, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
    have hodd : (2 * (m : ℂ) + 1) ≠ 0 := by
      have : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
      exact_mod_cast this
    have hfrac : (1 / 2 - ((m : ℂ) + 1))⁻¹ = -(2 * (1 / (2 * (m : ℂ) + 1))) := by
      rw [show (1 / 2 : ℂ) - ((m : ℂ) + 1) = -((2 * (m : ℂ) + 1) / 2) by ring]
      field_simp
    linear_combination ih + hrec + hfrac

private theorem digamma_three_half_sub {k : ℕ} (hk : 1 ≤ k) :
    Complex.digamma (3 / 2) - Complex.digamma (3 / 2 - (k : ℂ)) =
      2 * (1 - (oddHarmonic (k - 1) : ℂ)) := by
  have h1 : Complex.digamma (3 / 2) - Complex.digamma (1 / 2) = 2 := by
    have := digamma_add_half 1
    have ho : oddHarmonic 1 = 1 := by simp [oddHarmonic]
    rw [ho, Nat.cast_one, show (1 : ℂ) + 1 / 2 = 3 / 2 by ring] at this
    simpa using this
  have h2 := digamma_half_sub (k - 1)
  rw [Nat.cast_sub hk, Nat.cast_one,
    show (1 / 2 : ℂ) - ((k : ℂ) - 1) = 3 / 2 - (k : ℂ) by ring] at h2
  linear_combination h1 + h2

/-! ### Small-r rStirling evaluations for Proposition 1 -/

private theorem rStirling_r0 (v : ℕ) : rStirlingSecond (0 + v) (0 + v) v = 1 := by
  simpa using rStirlingSecond_add_self 0 v

private theorem rStirling_r1_k1 (v : ℕ) : rStirlingSecond (1 + v) (1 + v) v = 1 := by
  rw [rStirlingSecond_add_add]
  simp [sum_range_succ, Nat.stirlingSecond]

private theorem rStirling_r2_k1 (v : ℕ) : rStirlingSecond (2 + v) (1 + v) v = 2 * v + 1 := by
  rw [rStirlingSecond_add_add]
  simp [sum_range_succ, Nat.stirlingSecond]
  ring

private theorem rStirling_r2_k2 (v : ℕ) : rStirlingSecond (2 + v) (2 + v) v = 1 := by
  rw [rStirlingSecond_add_add]
  simp [sum_range_succ, Nat.stirlingSecond]

private theorem rStirling_r3_k1 (v : ℕ) :
    rStirlingSecond (3 + v) (1 + v) v = 3 * v ^ 2 + 3 * v + 1 := by
  rw [rStirlingSecond_add_add]
  simp [sum_range_succ, Nat.stirlingSecond]
  ring

private theorem rStirling_r3_k2 (v : ℕ) :
    rStirlingSecond (3 + v) (2 + v) v = 3 * v + 3 := by
  rw [rStirlingSecond_add_add]
  simp [sum_range_succ, Nat.stirlingSecond]
  ring

private theorem rStirling_r3_k3 (v : ℕ) : rStirlingSecond (3 + v) (3 + v) v = 1 := by
  rw [rStirlingSecond_add_add]
  simp [sum_range_succ, Nat.stirlingSecond]

end centralBinomHarmonicSumsClosed

open centralBinomHarmonicSumsClosed

@[expose] public section

/-- **Recurrence for central binomial sums with odd harmonic numbers.** For a natural number $n$,
let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, $c_n = \binom{2n}{n}/4^n$, and
for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$, with $0^0 = 1$. Then
$$S_0^O(n) = c_n \big((2n+1) O_n - 2n\big),$$
and for every $r \ge 1$
$$(2r+1) S_r^O(n) = n^r c_n \big((2n+1) O_n + 1\big) - S_r(n) +
2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^O(n).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 1 (`integers-2026-A109-thm-1`). -/
public theorem centralBinomPowSum_oddHarmonic_recursion (n : ℕ) :
    centralBinomPowSum oddHarmonic 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * oddHarmonic n - 2 * n) ∧
      ∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum oddHarmonic r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) * ((2 * n + 1) * oddHarmonic n + 1) -
            centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum oddHarmonic (r - j) n := by
  refine ⟨oddHarmonicSum_zero_exp n, ?_⟩
  intro r hr
  let b : ℕ → ℚ := fun j => (r.choose (j + 1) : ℚ) * (-1) ^ (j + 1)
  have he (k : ℕ) :
      (((k : ℚ) ^ r + 2 * k * ((k : ℚ) ^ r - ((k : ℚ) - 1) ^ r)) * oddHarmonic k +
        (k : ℚ) ^ r) * weight k =
      (2 * (r : ℚ) + 1) * (weight k * (k : ℚ) ^ r * oddHarmonic k) -
        2 * (weight k * ((∑ j ∈ Icc 1 (r - 1), b j * (k : ℚ) ^ (r - j)) * oddHarmonic k)) +
        weight k * (k : ℚ) ^ r * (1 : ℕ → ℚ) k := by
    rw [harmonicKernel _ r hr]
    dsimp only [b, Pi.one_apply]
    ring
  have ht := weighted_telescopeO n r hr
  simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_weighted_pow] at ht
  change (2 * (r : ℚ) + 1) * centralBinomPowSum oddHarmonic r n -
      2 * (∑ j ∈ Icc 1 (r - 1), b j * centralBinomPowSum oddHarmonic (r - j) n) +
      centralBinomPowSum 1 r n = (n : ℚ) ^ r * boundaryO n at ht
  dsimp only [boundaryO, weight, b] at ht
  linear_combination ht

/-- **Recurrence for central binomial sums with harmonic numbers of even index.** For a natural
number $n$, let $H_m = \sum_{i=1}^{m} 1/i$ be the harmonic numbers, $c_n = \binom{2n}{n}/4^n$,
and for natural $r$ let $S_r(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r$ and
$S_r^{2H}(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r H_{2k}$, with $0^0 = 1$. Then
$$S_0^{2H}(n) = c_n \big((2n+1) H_{2n} - (4n+1)\big) + 1;$$
for every $r \ge 1$
$$(2r+1) S_r^{2H}(n) = n^r c_n \Big((2n+1) H_{2n} + n + \frac{3}{2}\Big) + (-1)^r -
\frac{3}{2} S_r(n) + 2 \sum_{j=1}^{r-1} \binom{r}{j+1} (-1)^{j+1} S_{r-j}^{2H}(n) -
\sum_{j=0}^{r} \binom{r+1}{j} (-1)^{r-j} S_j(n);$$
and
$$S_1^{2H}(n) = \frac{1}{9} c_n \big(3n(2n+1) H_{2n} - 4n^2 + 7n + 3\big) - \frac{1}{3}.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 3 (`integers-2026-A109-thm-3`). -/
public theorem centralBinomPowSum_harmonic_two_mul_recursion (n : ℕ) :
    centralBinomPowSum (fun k => harmonic (2 * k)) 0 n =
        (n.centralBinom : ℚ) / 4 ^ n * ((2 * n + 1) * harmonic (2 * n) - (4 * n + 1)) + 1 ∧
      (∀ r : ℕ, 1 ≤ r →
        (2 * r + 1) * centralBinomPowSum (fun k => harmonic (2 * k)) r n =
          (n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) *
                ((2 * n + 1) * harmonic (2 * n) + n + 3 / 2) +
              (-1) ^ r - 3 / 2 * centralBinomPowSum 1 r n +
            2 * ∑ j ∈ Icc 1 (r - 1),
              ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
                centralBinomPowSum (fun k => harmonic (2 * k)) (r - j) n -
            ∑ j ∈ range (r + 1),
              (((r + 1).choose j : ℕ) : ℚ) * (-1) ^ (r - j) * centralBinomPowSum 1 j n) ∧
      centralBinomPowSum (fun k => harmonic (2 * k)) 1 n =
        1 / 9 * ((n.centralBinom : ℚ) / 4 ^ n) *
            (3 * n * (2 * n + 1) * harmonic (2 * n) - 4 * n ^ 2 + 7 * n + 3) - 1 / 3 := by
  have hO := centralBinomPowSum_oddHarmonic_recursion n
  have hH := centralBinomPowSum_harmonic_recursion n
  have ho := oddHarmonic_eq_harmonic n
  refine ⟨?_, ?_, ?_⟩
  · rw [centralBinomPowSum_harmonic_two_mul_eq, hO.1, hH.1]
    linear_combination ((n.centralBinom : ℚ) / 4 ^ n * (2 * n + 1)) * ho
  · intro r hr
    rw [centralBinomPowSum_harmonic_two_mul_eq]
    have hsum :
        ∑ j ∈ Icc 1 (r - 1), ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
            centralBinomPowSum (fun k => harmonic (2 * k)) (r - j) n =
          (∑ j ∈ Icc 1 (r - 1), ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
            centralBinomPowSum oddHarmonic (r - j) n) +
          (∑ j ∈ Icc 1 (r - 1), ((r.choose (j + 1) : ℕ) : ℚ) * (-1) ^ (j + 1) *
            centralBinomPowSum harmonic (r - j) n) / 2 := by
      simp_rw [centralBinomPowSum_harmonic_two_mul_eq, sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun _ _ => by ring
    rw [hsum]
    linear_combination hO.2 r hr + (1 / 2 : ℚ) * hH.2 r hr +
      ((n : ℚ) ^ r * ((n.centralBinom : ℚ) / 4 ^ n) * (2 * n + 1)) * ho
  · rw [centralBinomPowSum_harmonic_two_mul_eq,
      (centralBinomPowSum_oddHarmonic_one_two_three n).1,
      (centralBinomPowSum_harmonic_one_two_three n).1, oddHarmonic_succ n, ho]
    have hodd : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- **Power sums of $\binom{t}{k}(H_t - H_{t-k})$ in r-Stirling form.** Let $t$ be a complex
number that is not an integer. For complex $x$ write $\binom{x}{k} = x(x-1)\cdots(x-k+1)/k!$,
and write $H_x = \psi(x+1) + \gamma$, where $\psi$ is the digamma function and $\gamma$ is the
Euler–Mascheroni constant (only differences $H_x - H_y = \psi(x+1) - \psi(y+1)$ occur below).
Let ${a \brace b}_c$ denote the r-Stirling numbers of the second kind. For all natural numbers
$n$ and $r$ (with $0^0 = 1$),
$$\sum_{k=0}^{n} (-1)^k k^r \binom{t}{k} (H_t - H_{t-k}) =
\sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k} \binom{n-t}{n-k} (H_{k-t} - H_{n-t}).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Theorem 4 (`integers-2026-A109-thm-4`). -/
public theorem sum_choose_harmonic_diff_rStirling (n r : ℕ) (t : ℂ)
    (ht : ∀ m : ℤ, t ≠ m) :
    ∑ k ∈ range (n + 1),
        (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
          (Complex.digamma (t + 1) - Complex.digamma (t - k + 1)) =
      ∑ k ∈ range (min r n + 1),
        (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) *
          Ring.choose ((n : ℂ) - t) (n - k) *
            (Complex.digamma (k - t + 1) - Complex.digamma (n - t + 1)) := by
  have left (k : ℕ) (_ : k ∈ range (n + 1)) :
      HasDerivAt (fun z : ℂ => ((-1 : ℂ) ^ k * (k : ℂ) ^ r) * Ring.choose z k)
        ((-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
          (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))) t := by
    apply ((choose_hasDerivAt k t ht).const_mul _).congr_deriv
    ring
  have ht' (m : ℤ) : (n : ℂ) - t ≠ m := fun h =>
    ht ((n : ℤ) - m) (by push_cast; linear_combination -h)
  have right (k : ℕ) (hk : k ∈ range (min r n + 1)) :
      HasDerivAt (fun z : ℂ =>
          ((-1 : ℂ) ^ k * (k.factorial : ℂ) * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ)) *
            Ring.choose ((n : ℂ) - z) (n - k))
        ((-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) *
          Ring.choose ((n : ℂ) - t) (n - k) *
            (Complex.digamma (k - t + 1) - Complex.digamma (n - t + 1))) t := by
    have hkn := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
    have h := (choose_hasDerivAt (n - k) (n - t) ht').comp t
      ((hasDerivAt_id' t).const_sub (n : ℂ))
    apply (h.const_mul _).congr_deriv
    rw [Nat.cast_sub hkn, show (n : ℂ) - t - (n - k) = k - t by ring]
    ring
  have h := HasDerivAt.fun_sum left
  simp_rw [power_rStirling_convolution] at h
  exact h.unique (HasDerivAt.fun_sum right)

/-- **Power sums of $\binom{t}{k}(H_t - H_{t-k})$ for exponents up to three.** Let $n$ be a
natural number and $t$ a complex number that is not an integer. For complex $x$ write
$\binom{x}{k} = x(x-1)\cdots(x-k+1)/k!$, and write $H_x = \psi(x+1) + \gamma$, where $\psi$ is
the digamma function and $\gamma$ is the Euler–Mascheroni constant (only differences
$H_x - H_y = \psi(x+1) - \psi(y+1)$ occur below). For natural $r$ let
$L_r = \sum_{k=0}^{n} (-1)^k k^r \binom{t}{k} (H_t - H_{t-k})$ (with $0^0 = 1$), and for natural
$j$ let $A_j = \binom{n-t}{n-j} (H_{j-t} - H_{n-t})$ if $j \le n$ and $A_j = 0$ if $j > n$. Then
$L_0 = A_0$, $L_1 = -A_1 + n A_0$, $L_2 = 2 A_2 - (2n-1) A_1 + n^2 A_0$ and
$L_3 = -6 A_3 + 6(n-1) A_2 - (3n^2 - 3n + 1) A_1 + n^3 A_0$.

These are the cases $r = 0, 1, 2, 3$ of the paper's Theorem 4.

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 1 (`integers-2026-A109-prop-1`). -/
public theorem sum_choose_harmonic_diff_pow_le_three (n : ℕ) (t : ℂ)
    (ht : ∀ m : ℤ, t ≠ m) :
    let L : ℕ → ℂ := fun r => ∑ k ∈ range (n + 1),
      (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose t k *
        (Complex.digamma (t + 1) - Complex.digamma (t - k + 1))
    let A : ℕ → ℂ := fun j => if n < j then 0 else Ring.choose ((n : ℂ) - t) (n - j) *
      (Complex.digamma (j - t + 1) - Complex.digamma (n - t + 1))
    L 0 = A 0 ∧ L 1 = -A 1 + n * A 0 ∧ L 2 = 2 * A 2 - (2 * n - 1) * A 1 + n ^ 2 * A 0 ∧
      L 3 = -6 * A 3 + 6 * (n - 1) * A 2 - (3 * n ^ 2 - 3 * n + 1) * A 1 + n ^ 3 * A 0 := by
  intro L A
  have hthm (r : ℕ) : L r = ∑ k ∈ range (min r n + 1),
      (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) * A k := by
    rw [show L r = _ from sum_choose_harmonic_diff_rStirling n r t ht]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
    simp only [A, ite_eq_right (Nat.not_lt.mpr hkn)]
    ring
  have hA0 : A 0 = Ring.choose ((n : ℂ) - t) n *
      (Complex.digamma (0 - t + 1) - Complex.digamma (n - t + 1)) := by
    simp [A]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hthm 0]
    simp [rStirlingSecond_self]
  · rw [hthm 1]
    cases n with
    | zero => simp [A]
    | succ m =>
      rw [show min 1 (m + 1) = 1 by omega, sum_range_succ, sum_range_one]
      have h0 : rStirlingSecond (1 + (m + 1)) (m + 1) (m + 1) = m + 1 := by
        simpa using rStirlingSecond_add_self 1 (m + 1)
      have h1 : rStirlingSecond (1 + (m + 1 - 1)) (m + 1) (m + 1 - 1) = 1 := by
        simpa [Nat.add_comm 1 m] using rStirling_r1_k1 m
      simp only [Nat.sub_zero, h0, h1, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, Nat.cast_add]
      ring
  · rw [hthm 2]
    rcases n with _ | _ | m
    · simp [A]
    · rw [show min 2 1 = 1 by omega, sum_range_succ, sum_range_one]
      have h0 : rStirlingSecond (2 + 1) 1 1 = 1 := by simpa using rStirlingSecond_add_self 2 1
      have h1 : rStirlingSecond (2 + (1 - 1)) 1 (1 - 1) = 1 := by
        simpa using rStirling_r2_k1 0
      have hA2 : A 2 = 0 := by simp [A]
      simp only [Nat.sub_zero, h0, h1, hA2, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one]
      ring
    · rw [show min 2 (m + 2) = 2 by omega, sum_range_succ, sum_range_succ, sum_range_one]
      have h0 : rStirlingSecond (2 + (m + 2)) (m + 2) (m + 2) = (m + 2) ^ 2 :=
        rStirlingSecond_add_self 2 (m + 2)
      have h1 : rStirlingSecond (2 + (m + 2 - 1)) (m + 2) (m + 2 - 1) = 2 * (m + 1) + 1 := by
        simpa [show m + 2 - 1 = m + 1 by omega, show 1 + (m + 1) = m + 2 by omega] using
          rStirling_r2_k1 (m + 1)
      have h2 : rStirlingSecond (2 + (m + 2 - 2)) (m + 2) (m + 2 - 2) = 1 := by
        simpa [show m + 2 - 2 = m by omega, show 2 + m = m + 2 by omega] using rStirling_r2_k2 m
      simp only [Nat.sub_zero, h0, h1, h2]
      push_cast
      norm_num [Nat.factorial]
      ring
  · rw [hthm 3]
    rcases n with _ | _ | _ | m
    · simp [A]
    · rw [show min 3 1 = 1 by omega, sum_range_succ, sum_range_one]
      have h0 : rStirlingSecond (3 + 1) 1 1 = 1 := by simpa using rStirlingSecond_add_self 3 1
      have h1 : rStirlingSecond (3 + (1 - 1)) 1 (1 - 1) = 1 := by
        simpa using rStirling_r3_k1 0
      have hA2 : A 2 = 0 := by simp [A]
      have hA3 : A 3 = 0 := by simp [A]
      simp only [Nat.sub_zero, h0, h1, hA2, hA3]
      push_cast
      norm_num [Nat.factorial]
      ring
    · rw [show min 3 2 = 2 by omega, sum_range_succ, sum_range_succ, sum_range_one]
      have h0 : rStirlingSecond (3 + 2) 2 2 = 8 := by
        simpa using rStirlingSecond_add_self 3 2
      have h1 : rStirlingSecond (3 + (2 - 1)) 2 (2 - 1) = 7 := by
        simpa using rStirling_r3_k1 1
      have h2 : rStirlingSecond (3 + (2 - 2)) 2 (2 - 2) = 3 := by
        simpa using rStirling_r3_k2 0
      have hA3 : A 3 = 0 := by simp [A]
      simp only [Nat.sub_zero, h0, h1, h2, hA3]
      push_cast
      norm_num [Nat.factorial]
      ring
    · rw [show min 3 (m + 3) = 3 by omega, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_one]
      have h0 : rStirlingSecond (3 + (m + 3)) (m + 3) (m + 3) = (m + 3) ^ 3 :=
        rStirlingSecond_add_self 3 (m + 3)
      have h1 : rStirlingSecond (3 + (m + 3 - 1)) (m + 3) (m + 3 - 1) =
          3 * (m + 2) ^ 2 + 3 * (m + 2) + 1 := by
        simpa [show m + 3 - 1 = m + 2 by omega, show 1 + (m + 2) = m + 3 by omega] using
          rStirling_r3_k1 (m + 2)
      have h2 : rStirlingSecond (3 + (m + 3 - 2)) (m + 3) (m + 3 - 2) = 3 * (m + 1) + 3 := by
        simpa [show m + 3 - 2 = m + 1 by omega, show 2 + (m + 1) = m + 3 by omega] using
          rStirling_r3_k2 (m + 1)
      have h3 : rStirlingSecond (3 + (m + 3 - 3)) (m + 3) (m + 3 - 3) = 1 := by
        simpa [show m + 3 - 3 = m by omega, show 3 + m = m + 3 by omega] using rStirling_r3_k3 m
      simp only [Nat.sub_zero, h0, h1, h2, h3]
      push_cast
      norm_num [Nat.factorial]
      ring

/-- **Odd harmonic central binomial sums via r-Stirling numbers.** For natural numbers $n$ and
$r$, let $O_m = \sum_{i=1}^{m} 1/(2i-1)$ be the odd harmonic numbers, ${a \brace b}_s$ the
r-Stirling numbers of the second kind, and $S_r^O(n) = \sum_{k=0}^{n} \binom{2k}{k} 4^{-k} k^r O_k$,
with $0^0 = 1$. Then
$$S_r^O(n) = \frac{1}{4^n} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k} 4^k
\binom{2n+1}{2k+1} \binom{2(n-k)}{n-k} \binom{n}{k}^{-1} (O_{n+1} - O_{k+1}).$$
Moreover $S_0^O(n) = (2n+1) \binom{2n}{n} 4^{-n} (O_{n+1} - 1)$ and
$S_1^O(n) = \frac{n(2n+1)}{3} \binom{2n}{n} 4^{-n} \big(O_{n+1} - \frac{1}{3}\big)$.

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 2 (`integers-2026-A109-prop-2`). -/
public theorem centralBinomPowSum_oddHarmonic_eq_rStirling (n r : ℕ) :
    centralBinomPowSum oddHarmonic r n =
        1 / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) * 4 ^ k *
            ((2 * n + 1).choose (2 * k + 1) : ℚ) * ((n - k).centralBinom : ℚ) /
              (n.choose k : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) ∧
      centralBinomPowSum oddHarmonic 0 n =
        (2 * n + 1) * (n.centralBinom : ℚ) / 4 ^ n * (oddHarmonic (n + 1) - 1) ∧
      centralBinomPowSum oddHarmonic 1 n =
        n * (2 * n + 1) / 3 * (n.centralBinom : ℚ) / 4 ^ n * (oddHarmonic (n + 1) - 1 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Rat.cast_injective (α := ℂ)
    apply mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
    have h := sum_choose_harmonic_diff_rStirling n r (-(1 / 2 : ℂ)) neg_half_ne_int
    have hlhs :
        (-2 : ℂ) * ((centralBinomPowSum oddHarmonic r n : ℚ) : ℂ) =
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (-(1 / 2 : ℂ)) k *
            (Complex.digamma (-(1 / 2 : ℂ) + 1) - Complex.digamma (-(1 / 2 : ℂ) - k + 1)) := by
      simp only [centralBinomPowSum, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_ofNat, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [choose_neg_half k, show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring,
        show -(1 / 2 : ℂ) - k + 1 = 1 / 2 - k by ring, digamma_half_sub k]
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by simp [← mul_pow]
      have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      calc
        (-2 : ℂ) * ((k.centralBinom : ℂ) / 4 ^ k * (k : ℂ) ^ r * (oddHarmonic k : ℂ)) =
            ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k : ℂ) ^ r * (k.centralBinom : ℂ) / 4 ^ k *
              -(2 * (oddHarmonic k : ℂ))) := by rw [hsq]; ring
        _ = _ := by ring
    have hrhs :
        (-2 : ℂ) * ((1 / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) * 4 ^ k *
            ((2 * n + 1).choose (2 * k + 1) : ℚ) * ((n - k).centralBinom : ℚ) /
              (n.choose k : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) : ℚ) : ℂ) =
          ∑ k ∈ range (min r n + 1),
            (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) *
              Ring.choose ((n : ℂ) - -(1 / 2 : ℂ)) (n - k) *
                (Complex.digamma (k - -(1 / 2 : ℂ) + 1) -
                  Complex.digamma (n - -(1 / 2 : ℂ) + 1)) := by
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat,
        Rat.cast_sum, Rat.cast_neg, Rat.cast_natCast, Rat.cast_sub, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
      have hch := choose_add_half k (n - k)
      rw [Nat.add_sub_of_le hkn] at hch
      have hid : (((2 * n + 1).choose (2 * k + 1) : ℂ) * ((n - k).centralBinom : ℂ) /
          (n.choose k : ℂ)) = (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) * (n.choose k : ℂ) /
          ((2 * (k : ℂ) + 1) * (k.centralBinom : ℂ)) := by
        have hq := congrArg (Rat.cast : ℚ → ℂ) (centralBinom_choose_identity hkn)
        simpa using hq
      have hdig : Complex.digamma ((k : ℂ) - -(1 / 2 : ℂ) + 1) -
          Complex.digamma ((n : ℂ) - -(1 / 2 : ℂ) + 1) =
            -(2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ))) := by
        have h1 := digamma_add_half (k + 1)
        have h2 := digamma_add_half (n + 1)
        rw [Nat.cast_succ, show (k : ℂ) + 1 + 1 / 2 = (k : ℂ) - -(1 / 2 : ℂ) + 1 by ring] at h1
        rw [Nat.cast_succ, show (n : ℂ) + 1 + 1 / 2 = (n : ℂ) - -(1 / 2 : ℂ) + 1 by ring] at h2
        linear_combination h1 - h2
      rw [hdig, show (n : ℂ) - -(1 / 2 : ℂ) = (n : ℂ) + 1 / 2 by ring, hch]
      have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by
        have : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
        exact_mod_cast this
      have hkcb : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
      have hnc : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
      rw [h4n]
      calc
        _ = (-2 : ℂ) * (1 / ((4 : ℂ) ^ k * 4 ^ (n - k)) * ((-1 : ℂ) ^ k * k.factorial *
              (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) * 4 ^ k *
              (((2 * n + 1).choose (2 * k + 1) : ℂ) * ((n - k).centralBinom : ℂ) /
                (n.choose k : ℂ)) * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ)))) := by
          ring
        _ = _ := by rw [hid]; field_simp
    rw [hlhs, hrhs]
    exact h
  · rw [(centralBinomPowSum_oddHarmonic_recursion n).1, oddHarmonic_succ n]
    have hodd : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  · rw [(centralBinomPowSum_oddHarmonic_one_two_three n).1]
    ring

/-- **Central binomial sums weighted by $1 - O_{k-1}$, in r-Stirling form.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${a \brace b}_c$ denote the r-Stirling numbers of the second kind. For all natural numbers $n$ and
$r$,
$$\sum_{k=1}^{n} \frac{k^r \binom{2k}{k}}{4^k (2k-1)} (1 - O_{k-1}) =
\frac{\binom{2n}{n}}{4^n} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r+n-k \brace n}_{n-k}
\binom{n}{k} \frac{4^k}{\binom{2k}{k}} (O_n - O_k),$$
and in particular
$$\sum_{k=1}^{n} \frac{\binom{2k}{k}}{4^k (2k-1)} (1 - O_{k-1}) = \frac{\binom{2n}{n}}{4^n} O_n.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 3 (`integers-2026-A109-prop-3`). -/
public theorem sum_centralBinom_one_sub_oddHarmonic_eq_rStirling (n r : ℕ) :
    ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ r * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) *
            (n.choose k : ℚ) * 4 ^ k /
            (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k) ∧
      ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k.centralBinom : ℚ) *
          (1 - oddHarmonic (k - 1)) =
        (n.centralBinom : ℚ) / 4 ^ n * oddHarmonic n := by
  have hmain : ∀ r : ℕ,
      ∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ r * (k.centralBinom : ℚ) *
            (1 - oddHarmonic (k - 1)) =
          (n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min r n + 1),
            (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) *
              (n.choose k : ℚ) * 4 ^ k /
              (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k) := by
    intro r
    apply Rat.cast_injective (α := ℂ)
    apply mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
    have h := sum_choose_harmonic_diff_rStirling n r (1 / 2 : ℂ) pos_half_ne_int
    have hlhs :
        (-2 : ℂ) * ((∑ k ∈ Icc 1 n, 1 / (4 ^ k * (2 * (k : ℚ) - 1)) * (k : ℚ) ^ r *
          (k.centralBinom : ℚ) * (1 - oddHarmonic (k - 1)) : ℚ) : ℂ) =
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (k : ℂ) ^ r * Ring.choose (1 / 2 : ℂ) k *
            (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - k + 1)) := by
      rw [sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, sub_self, mul_zero, add_zero]
      have hIcc : Icc 1 n = (range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext k
        simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        constructor
        · intro hk; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hIcc, sum_map, Rat.cast_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Rat.cast_mul, Rat.cast_div,
        Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_natCast]
      rw [choose_pos_half (by omega : 1 ≤ k + 1), show (1 / 2 : ℂ) + 1 = 3 / 2 by ring,
        show (1 / 2 : ℂ) - ((k + 1 : ℕ) : ℂ) + 1 = 3 / 2 - ((k + 1 : ℕ) : ℂ) by ring,
        digamma_three_half_sub (by omega : 1 ≤ k + 1)]
      have hsign : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1 - 1) = -1 := by
        rw [← pow_add, show k + 1 + (k + 1 - 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
        norm_num
      calc
        (-2 : ℂ) * (1 / (4 ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℂ) - 1)) * ((k + 1 : ℕ) : ℂ) ^ r *
            ((k + 1).centralBinom : ℂ) * (1 - (oddHarmonic (k + 1 - 1) : ℂ))) =
          ((-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1 - 1)) *
            (2 * ((k + 1 : ℕ) : ℂ) ^ r * ((k + 1).centralBinom : ℂ) /
              (4 ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℂ) - 1)) *
              (1 - (oddHarmonic (k + 1 - 1) : ℂ))) := by rw [hsign]; ring
        _ = _ := by ring
    have hrhs :
        (-2 : ℂ) * (((n.centralBinom : ℚ) / 4 ^ n * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℚ) *
            (n.choose k : ℚ) * 4 ^ k /
            (k.centralBinom : ℚ) * (oddHarmonic n - oddHarmonic k) : ℚ) : ℂ) =
          ∑ k ∈ range (min r n + 1),
            (-1 : ℂ) ^ k * k.factorial * (rStirlingSecond (r + (n - k)) n (n - k) : ℂ) *
              Ring.choose ((n : ℂ) - 1 / 2) (n - k) *
                (Complex.digamma (k - (1 / 2 : ℂ) + 1) -
                  Complex.digamma (n - (1 / 2 : ℂ) + 1)) := by
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum,
        Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_sub, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
      have hch := choose_sub_half k (n - k)
      rw [Nat.add_sub_of_le hkn] at hch
      have hdig : Complex.digamma ((k : ℂ) - 1 / 2 + 1) -
          Complex.digamma ((n : ℂ) - 1 / 2 + 1) =
            -(2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ))) := by
        have h1 := digamma_add_half k
        have h2 := digamma_add_half n
        rw [show (k : ℂ) - 1 / 2 + 1 = (k : ℂ) + 1 / 2 by ring,
          show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring]
        linear_combination h1 - h2
      rw [hch, hdig]
      have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hkcb : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
      rw [h4n]
      field_simp
    rw [hlhs, hrhs]
    exact h
  refine ⟨hmain r, ?_⟩
  simpa [rStirlingSecond_self] using hmain 0

/-- **Power-weighted convolution of $4^k$ with $\binom{2m}{m} O_m$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n} 4^k \binom{2(n-k)}{n-k} k^r O_{n-k} =
(2n+1) \binom{2n}{n} \sum_{k=0}^{r} \frac{4^k\, k!}{(2k+1) \binom{2k}{k}} {r \brace k}
\binom{n}{k} (O_{n+1} - O_{k+1}).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 4 (`integers-2026-A109-prop-4`). -/
public theorem sum_four_pow_centralBinom_oddHarmonic_eq_stirling (n r : ℕ) :
    ∑ k ∈ range (n + 1), 4 ^ k * ((n - k).centralBinom : ℚ) * (k : ℚ) ^ r * oddHarmonic (n - k) =
      (2 * n + 1) * (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1),
        4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) /
          (k.centralBinom : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) := by
  apply Rat.cast_injective (α := ℂ)
  have hfac : ((-2 : ℂ) * (-1 : ℂ) ^ n / 4 ^ n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hfac
  have h := sum_choose_sub_harmonic_diff_stirling n r (-(1 / 2 : ℂ)) neg_half_ne_int
  have hlhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n / 4 ^ n) *
        ((∑ k ∈ range (n + 1), 4 ^ k * ((n - k).centralBinom : ℚ) * (k : ℚ) ^ r *
          oddHarmonic (n - k) : ℚ) : ℂ) =
        ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * Ring.choose (-(1 / 2 : ℂ)) (n - k) * (k : ℂ) ^ r *
          (Complex.digamma (-(1 / 2 : ℂ) + 1) - Complex.digamma (-(1 / 2 : ℂ) - n + k + 1)) := by
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [choose_neg_half (n - k), show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring,
      show -(1 / 2 : ℂ) - n + k + 1 = 1 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      digamma_half_sub (n - k)]
    have hsign : (-1 : ℂ) ^ n = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsign, h4n]
    field_simp
  have hshrink :
      ∑ k ∈ range (r + 1),
          4 ^ k / (2 * (k : ℚ) + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
            (n.choose k : ℚ) / (k.centralBinom : ℚ) *
            (oddHarmonic (n + 1) - oddHarmonic (k + 1)) =
        ∑ k ∈ range (min r n + 1),
          4 ^ k / (2 * (k : ℚ) + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
            (n.choose k : ℚ) / (k.centralBinom : ℚ) *
            (oddHarmonic (n + 1) - oddHarmonic (k + 1)) := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left r n))) fun k hk hmin => ?_
    have hnk : n < k := by simp only [mem_range] at hk hmin; omega
    simp [Nat.choose_eq_zero_of_lt hnk]
  have hrhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n / 4 ^ n) *
        (((2 * n + 1) * (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1),
          4 ^ k / (2 * k + 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) * (n.choose k : ℚ) /
            (k.centralBinom : ℚ) * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) : ℚ) : ℂ) =
        (-1 : ℂ) ^ n * ∑ k ∈ range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
            Ring.choose ((n : ℂ) - -(1 / 2 : ℂ)) (n - k) *
              (Complex.digamma (k - -(1 / 2 : ℂ) + 1) -
                Complex.digamma (n - -(1 / 2 : ℂ) + 1)) := by
    rw [hshrink]
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
    have hch := choose_add_half k (n - k)
    rw [Nat.add_sub_of_le hkn] at hch
    have hdig : Complex.digamma ((k : ℂ) - -(1 / 2 : ℂ) + 1) -
        Complex.digamma ((n : ℂ) - -(1 / 2 : ℂ) + 1) =
          -(2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ))) := by
      have h1 := digamma_add_half (k + 1)
      have h2 := digamma_add_half (n + 1)
      rw [Nat.cast_succ, show (k : ℂ) + 1 + 1 / 2 = (k : ℂ) - -(1 / 2 : ℂ) + 1 by ring] at h1
      rw [Nat.cast_succ, show (n : ℂ) + 1 + 1 / 2 = (n : ℂ) - -(1 / 2 : ℂ) + 1 by ring] at h2
      linear_combination h1 - h2
    rw [hdig, show (n : ℂ) - -(1 / 2 : ℂ) = (n : ℂ) + 1 / 2 by ring, hch]
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by
      have : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
      exact_mod_cast this
    have hkcb : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
    rw [h4n]
    field_simp
  rw [hlhs, hrhs]
  exact h

/-- **Power-weighted convolution of $4^k$ with $\binom{2m}{m} (1 - O_{m-1})/(2m-1)$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n-1} \frac{4^k}{2(n-k)-1} \binom{2(n-k)}{n-k} k^r (1 - O_{n-k-1}) =
\binom{2n}{n} \sum_{k=0}^{r} \frac{4^k}{\binom{2k}{k}} k! {r \brace k} \binom{n}{k}
(O_n - O_k).$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 5 (`integers-2026-A109-prop-5`). -/
public theorem sum_four_pow_centralBinom_one_sub_oddHarmonic_eq_stirling (n r : ℕ) :
    ∑ k ∈ range n, 4 ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * ((n - k).centralBinom : ℚ) *
        (k : ℚ) ^ r * (1 - oddHarmonic (n - k - 1)) =
      (n.centralBinom : ℚ) * ∑ k ∈ range (r + 1),
        4 ^ k / (k.centralBinom : ℚ) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
          (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k) := by
  apply Rat.cast_injective (α := ℂ)
  have hfac : ((-2 : ℂ) * (-1 : ℂ) ^ n / 4 ^ n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hfac
  have h := sum_choose_sub_harmonic_diff_stirling n r (1 / 2 : ℂ) pos_half_ne_int
  have hlhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n / 4 ^ n) *
        ((∑ k ∈ range n, 4 ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * ((n - k).centralBinom : ℚ) *
          (k : ℚ) ^ r * (1 - oddHarmonic (n - k - 1)) : ℚ) : ℂ) =
        ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * Ring.choose (1 / 2 : ℂ) (n - k) * (k : ℂ) ^ r *
          (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - n + k + 1)) := by
    rw [sum_range_succ, show (1 / 2 : ℂ) - n + n + 1 = (1 / 2 : ℂ) + 1 by ring, sub_self,
      mul_zero, add_zero]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_sub, Rat.cast_natCast, Rat.cast_one, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k < n := mem_range.mp hk
    rw [choose_pos_half (by omega : 1 ≤ n - k), show (1 / 2 : ℂ) + 1 = 3 / 2 by ring,
      show (1 / 2 : ℂ) - n + k + 1 = 3 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn.le]; ring,
      digamma_three_half_sub (by omega : 1 ≤ n - k)]
    have hsign : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - k - 1)) := by
      have h1 : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (k + (n - k - 1) + 1) := by
        congr 1; omega
      rw [h1, pow_succ, pow_add]
      ring
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hodd : (2 * ((n - k : ℕ) : ℂ) - 1) ≠ 0 := by
      have : (2 * ((n - k : ℕ) : ℚ) - 1) ≠ 0 := by
        have hpos : (1 : ℚ) ≤ ((n - k : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n - k by omega)
        linarith
      exact_mod_cast this
    rw [hsign, h4n]
    field_simp
  have hshrink :
      ∑ k ∈ range (r + 1),
          4 ^ k / (k.centralBinom : ℚ) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
            (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k) =
        ∑ k ∈ range (min r n + 1),
          4 ^ k / (k.centralBinom : ℚ) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
            (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k) := by
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left r n))) fun k hk hmin => ?_
    have hnk : n < k := by simp only [mem_range] at hk hmin; omega
    simp [Nat.choose_eq_zero_of_lt hnk]
  have hrhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n / 4 ^ n) *
        (((n.centralBinom : ℚ) * ∑ k ∈ range (r + 1),
          4 ^ k / (k.centralBinom : ℚ) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
            (n.choose k : ℚ) * (oddHarmonic n - oddHarmonic k) : ℚ) : ℂ) =
        (-1 : ℂ) ^ n * ∑ k ∈ range (min r n + 1),
          (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
            Ring.choose ((n : ℂ) - 1 / 2) (n - k) *
              (Complex.digamma (k - (1 / 2 : ℂ) + 1) -
                Complex.digamma (n - (1 / 2 : ℂ) + 1)) := by
    rw [hshrink]
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_sub, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
    have hch := choose_sub_half k (n - k)
    rw [Nat.add_sub_of_le hkn] at hch
    have hdig : Complex.digamma ((k : ℂ) - 1 / 2 + 1) -
        Complex.digamma ((n : ℂ) - 1 / 2 + 1) =
          -(2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ))) := by
      have h1 := digamma_add_half k
      have h2 := digamma_add_half n
      rw [show (k : ℂ) - 1 / 2 + 1 = (k : ℂ) + 1 / 2 by ring,
        show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring]
      linear_combination h1 - h2
    rw [hch, hdig]
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hkcb : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
    rw [h4n]
    field_simp
  rw [hlhs, hrhs]
  exact h

/-- **Alternating reciprocal central binomial sum with $O_{n+1} - O_{k+1}$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n} \frac{(-1)^k}{2k+1} \binom{n}{k} \frac{4^k}{\binom{2k}{k}} k^r
(O_{n+1} - O_{k+1}) =
\frac{1}{(2n+1)\binom{2n}{n}} \sum_{k=0}^{\min(r,n)} (-1)^k k! {r \brace k} 4^k
\binom{2(n-k)}{n-k} O_{n-k}.$$

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 6 (`integers-2026-A109-prop-6`). -/
public theorem sum_alternating_inv_centralBinom_oddHarmonic_eq_stirling (n r : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * 4 ^ k /
        (k.centralBinom : ℚ) * (k : ℚ) ^ r * (oddHarmonic (n + 1) - oddHarmonic (k + 1)) =
      1 / ((2 * n + 1) * (n.centralBinom : ℚ)) * ∑ k ∈ range (min r n + 1),
        (-1) ^ k * k.factorial * (Nat.stirlingSecond r k : ℚ) * 4 ^ k *
          ((n - k).centralBinom : ℚ) * oddHarmonic (n - k) := by
  apply Rat.cast_injective (α := ℂ)
  have h2n1 : (2 * (n : ℂ) + 1) ≠ 0 := by
    have : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have hncb : (n.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  have hfac : ((-2 : ℂ) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) / 4 ^ n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
      h2n1) hncb) (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hfac
  have h := sum_choose_sub_harmonic_diff_stirling_dual n r (-(1 / 2 : ℂ)) neg_half_ne_int
  have hlhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) / 4 ^ n) *
        ((∑ k ∈ range (n + 1), (-1) ^ k / (2 * (k : ℚ) + 1) * (n.choose k : ℚ) * 4 ^ k /
          (k.centralBinom : ℚ) * (k : ℚ) ^ r *
          (oddHarmonic (n + 1) - oddHarmonic (k + 1)) : ℚ) : ℂ) =
        ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (n - k) * Ring.choose ((n : ℂ) - -(1 / 2 : ℂ)) (n - k) *
          (k : ℂ) ^ r * (Complex.digamma (k - -(1 / 2 : ℂ) + 1) -
            Complex.digamma (n - -(1 / 2 : ℂ) + 1)) := by
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sub, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hch := choose_add_half k (n - k)
    rw [Nat.add_sub_of_le hkn] at hch
    have hdig : Complex.digamma ((k : ℂ) - -(1 / 2 : ℂ) + 1) -
        Complex.digamma ((n : ℂ) - -(1 / 2 : ℂ) + 1) =
          -(2 * ((oddHarmonic (n + 1) : ℂ) - (oddHarmonic (k + 1) : ℂ))) := by
      have h1 := digamma_add_half (k + 1)
      have h2 := digamma_add_half (n + 1)
      rw [Nat.cast_succ, show (k : ℂ) + 1 + 1 / 2 = (k : ℂ) - -(1 / 2 : ℂ) + 1 by ring] at h1
      rw [Nat.cast_succ, show (n : ℂ) + 1 + 1 / 2 = (n : ℂ) - -(1 / 2 : ℂ) + 1 by ring] at h2
      linear_combination h1 - h2
    rw [hdig, show (n : ℂ) - -(1 / 2 : ℂ) = (n : ℂ) + 1 / 2 by ring, hch]
    have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2k1 : (2 * (k : ℂ) + 1) ≠ 0 := by
      have : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
      exact_mod_cast this
    have hkcb : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
    rw [hsign, h4n]
    field_simp
  have hrhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * (n.centralBinom : ℂ) / 4 ^ n) *
        ((1 / ((2 * n + 1) * (n.centralBinom : ℚ)) * ∑ k ∈ range (min r n + 1),
          (-1) ^ k * k.factorial * (Nat.stirlingSecond r k : ℚ) * 4 ^ k *
            ((n - k).centralBinom : ℚ) * oddHarmonic (n - k) : ℚ) : ℂ) =
        ∑ k ∈ range (min r n + 1), (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
          Ring.choose (-(1 / 2 : ℂ)) (n - k) *
            (Complex.digamma (-(1 / 2 : ℂ) + 1) - Complex.digamma (-(1 / 2 : ℂ) - n + k + 1)) := by
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_sum, Rat.cast_pow, Rat.cast_neg, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) (min_le_right r n)
    rw [choose_neg_half (n - k), show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring,
      show -(1 / 2 : ℂ) - n + k + 1 = 1 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn]; ring,
      digamma_half_sub (n - k)]
    have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hsign, h4n]
    field_simp
  rw [hlhs, hrhs]
  exact h

/-- **Alternating reciprocal central binomial sum with $O_n - O_k$.** Let
$O_m = \sum_{j=1}^{m} \frac{1}{2j-1}$ be the odd harmonic numbers (so $O_0 = 0$) and let
${r \brace k}$ denote the Stirling numbers of the second kind. For all natural numbers $n$ and $r$
(with $0^0 = 1$),
$$\sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{4^k}{\binom{2k}{k}} k^r (O_n - O_k) =
\frac{1}{\binom{2n}{n}} \sum_{k=0}^{\min(r,\, n-1)} \frac{(-1)^k}{2(n-k)-1}\, k! {r \brace k}
4^k \binom{2(n-k)}{n-k} (1 - O_{n-k-1}),$$
where the right-hand sum is empty when $n = 0$.

The paper's right-hand sum runs over all $k \le r$; its term $k = n$ vanishes there because
$1 - O_{-1} = 0$, so it is dropped here.

Source: Kunle Adegoke and Robert Frontczak, *Three Classes of Combinatorial Sums Involving
Central Binomial Coefficients and Harmonic Numbers*, INTEGERS 26 (2026), Article A109,
Proposition 7 (`integers-2026-A109-prop-7`). -/
public theorem sum_alternating_inv_centralBinom_oddHarmonic_sub_eq_stirling (n r : ℕ) :
    ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℚ) * 4 ^ k / (k.centralBinom : ℚ) *
        (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k) =
      1 / (n.centralBinom : ℚ) * ∑ k ∈ range (min (r + 1) n),
        (-1) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
          4 ^ k * ((n - k).centralBinom : ℚ) * (1 - oddHarmonic (n - k - 1)) := by
  apply Rat.cast_injective (α := ℂ)
  have hncb : (n.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  have hfac : ((-2 : ℂ) * (-1 : ℂ) ^ n * (n.centralBinom : ℂ) / 4 ^ n) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hncb)
      (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hfac
  have h := sum_choose_sub_harmonic_diff_stirling_dual n r (1 / 2 : ℂ) pos_half_ne_int
  have hlhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n * (n.centralBinom : ℂ) / 4 ^ n) *
        ((∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℚ) * 4 ^ k / (k.centralBinom : ℚ) *
          (k : ℚ) ^ r * (oddHarmonic n - oddHarmonic k) : ℚ) : ℂ) =
        ∑ k ∈ range (n + 1), (-1 : ℂ) ^ (n - k) * Ring.choose ((n : ℂ) - 1 / 2) (n - k) *
          (k : ℂ) ^ r * (Complex.digamma (k - (1 / 2 : ℂ) + 1) -
            Complex.digamma (n - (1 / 2 : ℂ) + 1)) := by
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_sub, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hch := choose_sub_half k (n - k)
    rw [Nat.add_sub_of_le hkn] at hch
    have hdig : Complex.digamma ((k : ℂ) - 1 / 2 + 1) -
        Complex.digamma ((n : ℂ) - 1 / 2 + 1) =
          -(2 * ((oddHarmonic n : ℂ) - (oddHarmonic k : ℂ))) := by
      have h1 := digamma_add_half k
      have h2 := digamma_add_half n
      rw [show (k : ℂ) - 1 / 2 + 1 = (k : ℂ) + 1 / 2 by ring,
        show (n : ℂ) - 1 / 2 + 1 = (n : ℂ) + 1 / 2 by ring]
      linear_combination h1 - h2
    rw [hch, hdig]
    have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
      rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
      norm_num
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hkcb : (k.centralBinom : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
    rw [hsign, h4n]
    field_simp
  have hdrop :
      ∑ k ∈ range (min r n + 1), (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
          Ring.choose (1 / 2 : ℂ) (n - k) *
            (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - n + k + 1)) =
        ∑ k ∈ range (min (r + 1) n), (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
          Ring.choose (1 / 2 : ℂ) (n - k) *
            (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - n + k + 1)) := by
    symm
    refine sum_subset (range_mono (by omega)) fun k hk hmin => ?_
    have hkn : k = n := by simp only [mem_range] at hk hmin; omega
    subst hkn
    rw [show (1 / 2 : ℂ) - (k : ℂ) + (k : ℂ) + 1 = (1 / 2 : ℂ) + 1 by ring, sub_self, mul_zero]
  have hrhs :
      ((-2 : ℂ) * (-1 : ℂ) ^ n * (n.centralBinom : ℂ) / 4 ^ n) *
        ((1 / (n.centralBinom : ℚ) * ∑ k ∈ range (min (r + 1) n),
          (-1) ^ k / (2 * ((n - k : ℕ) : ℚ) - 1) * k.factorial * (Nat.stirlingSecond r k : ℚ) *
            4 ^ k * ((n - k).centralBinom : ℚ) * (1 - oddHarmonic (n - k - 1)) : ℚ) : ℂ) =
        ∑ k ∈ range (min r n + 1), (k.factorial : ℂ) * (Nat.stirlingSecond r k : ℂ) *
          Ring.choose (1 / 2 : ℂ) (n - k) *
            (Complex.digamma ((1 / 2 : ℂ) + 1) - Complex.digamma ((1 / 2 : ℂ) - n + k + 1)) := by
    rw [hdrop]
    simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_sub, Rat.cast_ofNat, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k < n := lt_of_lt_of_le (mem_range.mp hk) (min_le_right (r + 1) n)
    rw [choose_pos_half (by omega : 1 ≤ n - k), show (1 / 2 : ℂ) + 1 = 3 / 2 by ring,
      show (1 / 2 : ℂ) - n + k + 1 = 3 / 2 - ((n - k : ℕ) : ℂ) by
        rw [Nat.cast_sub hkn.le]; ring,
      digamma_three_half_sub (by omega : 1 ≤ n - k)]
    have hsign : (-1 : ℂ) ^ (n - k - 1) = -((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) := by
      have h1 : (-1 : ℂ) ^ (n + k) = (-1 : ℂ) ^ ((n - k - 1) + 2 * k + 1) := by
        congr 1; omega
      rw [← pow_add, h1, pow_succ, pow_add, pow_mul]
      norm_num
    have h4n : (4 : ℂ) ^ n = (4 : ℂ) ^ k * (4 : ℂ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4nk : (4 : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hodd : (2 * ((n - k : ℕ) : ℂ) - 1) ≠ 0 := by
      have : (2 * ((n - k : ℕ) : ℚ) - 1) ≠ 0 := by
        have hpos : (1 : ℚ) ≤ ((n - k : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n - k by omega)
        linarith
      exact_mod_cast this
    rw [hsign, h4n]
    field_simp
  rw [hlhs, hrhs]
  exact h

end

end MetaMathlibExt
