/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.LinearAlgebra.PowerSumMatrix
public import MathlibExt.LinearAlgebra.PowerSumMatrixBinomialRatio
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Power-sum trace formula and asymptotic equivalence

Proves Theorems 2 and 3 of Ding–Zhu–Wang (2025):

* `sum_pow_eq_W_formula`: expresses `∑_{i=1}^n i^k` in terms of
  `W(n, r) = ∑_{i=1}^n (i/(n+1))^r (1 - i/(n+1))^r` via the Girard–Waring trace formula
  (`trace_pow_two`).
* `sum_pow_isEquivalent`: proves asymptotic equivalence of `∑_{i=1}^n i^k` with the weighted
  binomial-ratio sum, using `sum_choose_div_choose_eq` and elementary telescoping bounds.

Source: Peiran Ding, Yanjun Zhu and Lei Wang, "A New Formula for the Sum of Integer Powers Based
on Elementary Matrix Theory", *INTEGERS* 25 (2025), Article A98, Theorems 2 and 3.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.LinearAlgebra.PowerSumMatrixWanted

open Finset Filter Topology

private lemma pow_add_one_sub_pow (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    x ^ k + (1 - x) ^ k =
      (k : ℝ) * ∑ r ∈ Finset.range (k / 2 + 1),
        (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) * (Nat.choose (k - r) r : ℝ) *
          (x ^ r * (1 - x) ^ r) := by
  by_cases hk2 : 2 ≤ k
  · let c (r : ℕ) : ℝ := (-1 : ℝ) ^ r *
      (((k - r - 1).factorial : ℝ) / ((r.factorial : ℝ) * ((k - 2 * r).factorial : ℝ)))
    have htrace : x ^ k + (1 - x) ^ k =
        (k : ℝ) * ∑ r ∈ Finset.range (k / 2 + 1), c r * (x ^ r * (1 - x) ^ r) := by
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![x, 1 - x]
      have hpow : (M ^ k).trace = x ^ k + (1 - x) ^ k := by
        simp [M, Matrix.diagonal_pow, Fin.sum_univ_two]
      have htr : M.trace = 1 := by simp [M, Fin.sum_univ_two]
      have hdet : M.det = x * (1 - x) := by simp [M, Matrix.det_diagonal, Fin.prod_univ_two]
      obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
      · simpa only [hpow, hdet, htr, one_pow, mul_one, mul_pow, c, Nat.cast_mul,
          Nat.cast_ofNat, show 2 * m / 2 = m by omega] using (trace_pow_two M m (by omega)).1
      · have hindex (r : ℕ) : 2 * m + 1 - r - 1 = 2 * m - r := by omega
        simpa only [hpow, hdet, htr, one_pow, mul_one, mul_pow, c, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one, hindex, show (2 * m + 1) / 2 = m by omega] using
          (trace_pow_two M m (by omega)).2
    rw [htrace]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hkr : 0 < k - r := by omega
    have hrk : r ≤ k - r := by omega
    have hsub : k - r - r = k - 2 * r := by omega
    have hkrR : ((k - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hkr.ne'
    have hchoose : (k - r).choose r * r.factorial * (k - 2 * r).factorial =
        (k - r) * (k - r - 1).factorial := calc
      _ = (k - r).factorial := by
        simpa only [hsub] using Nat.choose_mul_factorial_mul_factorial hrk
      _ = _ := by
        simpa only [Nat.sub_add_cancel (show 1 ≤ k - r by omega)] using
          Nat.factorial_succ (k - r - 1)
    have hcoeff : ((k - r).choose r : ℝ) / ((k - r : ℕ) : ℝ) =
        ((k - r - 1).factorial : ℝ) / ((r.factorial : ℝ) * ((k - 2 * r).factorial : ℝ)) := by
      apply (div_eq_div_iff hkrR (by positivity)).2
      rw [← mul_assoc, mul_comm _ ((k - r : ℕ) : ℝ)]
      exact_mod_cast hchoose
    simp only [c, ← hcoeff]
    ring
  · have hk1 : k = 1 := by omega
    subst hk1
    norm_num [Finset.sum_range_succ]

/-- **Theorem 2**: for positive integers `k` and `n`,
`S(n, k) = k (n+1)^k / 2 * ∑_{r=0}^{⌊k/2⌋}
  (-1)^r / (k - r) * C(k - r, r) * W(n, r)` with
`W(n, r) = ∑_{i=1}^n (i/(n+1))^r (1 - i/(n+1))^r`
(Section 2.4). Stated for every `n ∈ ℕ` (both sides
vanish at `n = 0`).

Source: Peiran Ding, Yanjun Zhu and Lei Wang, "A New
Formula for the Sum of Integer Powers Based on
Elementary Matrix Theory", INTEGERS 25 (2025), Article A98, Theorem 2
(`integers-2025-A98-thm-2`). -/
public theorem sum_pow_eq_W_formula (n k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k =
      (k : ℝ) * ((n : ℝ) + 1) ^ k / 2 *
        ∑ r ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) *
            (Nat.choose (k - r) r : ℝ) *
            ∑ i ∈ Finset.Icc 1 n,
              ((i : ℝ) / ((n : ℝ) + 1)) ^ r *
                (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ r := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hreflect :
      ∑ i ∈ Finset.Icc 1 n, (((n + 1 - i : ℕ) : ℝ)) ^ k = ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k := by
    refine Finset.sum_bij (fun i _ => n + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      refine ⟨n + 1 - j, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj; omega
    · intro i _; rfl
  have hpoint : ∀ i ∈ Finset.Icc 1 n,
      (i : ℝ) ^ k + (((n + 1 - i : ℕ) : ℝ)) ^ k =
        (k : ℝ) * ((n : ℝ) + 1) ^ k *
          ∑ r ∈ Finset.range (k / 2 + 1),
            (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) * (Nat.choose (k - r) r : ℝ) *
              (((i : ℝ) / ((n : ℝ) + 1)) ^ r * (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ r) := by
    intro i hi
    have hin : i ≤ n + 1 := by simp only [Finset.mem_Icc] at hi; omega
    have h1 : ((n : ℝ) + 1) ^ k * ((i : ℝ) / ((n : ℝ) + 1)) ^ k = (i : ℝ) ^ k := by
      rw [← mul_pow, mul_div_cancel₀ _ hn1.ne']
    have h2 :
        ((n : ℝ) + 1) ^ k * (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ k = (((n + 1 - i : ℕ) : ℝ)) ^ k := by
      rw [← mul_pow, mul_sub, mul_one, mul_div_cancel₀ _ hn1.ne', Nat.cast_sub hin, Nat.cast_add,
        Nat.cast_one]
    have hpw := congrArg (((n : ℝ) + 1) ^ k * ·)
      (pow_add_one_sub_pow k hk ((i : ℝ) / ((n : ℝ) + 1)))
    rw [mul_add, h1, h2] at hpw
    rw [hpw]
    ring
  have hsum :
      2 * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k =
        (k : ℝ) * ((n : ℝ) + 1) ^ k *
          ∑ r ∈ Finset.range (k / 2 + 1),
            (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) * (Nat.choose (k - r) r : ℝ) *
              ∑ i ∈ Finset.Icc 1 n,
                ((i : ℝ) / ((n : ℝ) + 1)) ^ r * (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ r := by
    calc 2 * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k
        = (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) +
            ∑ i ∈ Finset.Icc 1 n, (((n + 1 - i : ℕ) : ℝ)) ^ k := by rw [hreflect]; ring
      _ = ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) ^ k + (((n + 1 - i : ℕ) : ℝ)) ^ k) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ i ∈ Finset.Icc 1 n, ((k : ℝ) * ((n : ℝ) + 1) ^ k *
            ∑ r ∈ Finset.range (k / 2 + 1),
              (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) * (Nat.choose (k - r) r : ℝ) *
                (((i : ℝ) / ((n : ℝ) + 1)) ^ r * (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ r)) :=
            Finset.sum_congr rfl hpoint
      _ = (k : ℝ) * ((n : ℝ) + 1) ^ k *
            ∑ i ∈ Finset.Icc 1 n, ∑ r ∈ Finset.range (k / 2 + 1),
              (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) * (Nat.choose (k - r) r : ℝ) *
                (((i : ℝ) / ((n : ℝ) + 1)) ^ r * (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ r) := by
            rw [← Finset.mul_sum]
      _ = (k : ℝ) * ((n : ℝ) + 1) ^ k *
            ∑ r ∈ Finset.range (k / 2 + 1), ∑ i ∈ Finset.Icc 1 n,
              (-1 : ℝ) ^ r / ((k - r : ℕ) : ℝ) * (Nat.choose (k - r) r : ℝ) *
                (((i : ℝ) / ((n : ℝ) + 1)) ^ r * (1 - (i : ℝ) / ((n : ℝ) + 1)) ^ r) := by
            rw [Finset.sum_comm]
      _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.mul_sum]
  linarith

private lemma pow_succ_sub_pow_succ_bounds (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((k : ℝ) + 1) * a ^ k * (b - a) ≤ b ^ (k + 1) - a ^ (k + 1) ∧
      b ^ (k + 1) - a ^ (k + 1) ≤ ((k : ℝ) + 1) * b ^ k * (b - a) := by
  have hgeom : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), b ^ j * a ^ (m - j)) * (b - a) =
      b ^ (m + 1) - a ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub, pow_zero, one_mul, Nat.sub_zero, pow_succ']
      have hfactor :
          ∑ j ∈ Finset.range (m + 1), b * b ^ j * a ^ (m - j) =
            b * ∑ j ∈ Finset.range (m + 1), b ^ j * a ^ (m - j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, add_mul, mul_assoc, ih]
      ring
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hb : 0 ≤ b := ha.trans hab
  have hlo : ((k : ℝ) + 1) * a ^ k ≤ ∑ j ∈ Finset.range (k + 1), b ^ j * a ^ (k - j) := by
    have hconst : ∑ _j ∈ Finset.range (k + 1), a ^ k = ((k : ℝ) + 1) * a ^ k := by
      simp [Finset.sum_const, Nat.cast_add]
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsplit : a ^ k = a ^ j * a ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab j) (pow_nonneg ha _)
  have hhi : ∑ j ∈ Finset.range (k + 1), b ^ j * a ^ (k - j) ≤ ((k : ℝ) + 1) * b ^ k := by
    have hconst : ∑ _j ∈ Finset.range (k + 1), b ^ k = ((k : ℝ) + 1) * b ^ k := by
      simp [Finset.sum_const, Nat.cast_add]
    rw [← hconst]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsplit : b ^ k = b ^ j * b ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (k - j)) (pow_nonneg hb _)
  rw [← hgeom k]
  exact ⟨mul_le_mul_of_nonneg_right hlo hba, mul_le_mul_of_nonneg_right hhi hba⟩

private lemma sum_pow_bounds (k n : ℕ) :
    (n : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k ∧
      ((k : ℝ) + 1) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ (k + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hsplit :
        ∑ i ∈ Finset.Icc 1 (n + 1), (i : ℝ) ^ k =
          (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) + ((n : ℝ) + 1) ^ k := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.cast_add, Nat.cast_one]
    have h1 := (pow_succ_sub_pow_succ_bounds k (Nat.cast_nonneg n)
      (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)).2
    have h2 := (pow_succ_sub_pow_succ_bounds k (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      (show (n : ℝ) + 1 ≤ (n : ℝ) + 2 by linarith)).1
    rw [hsplit, mul_add, Nat.cast_add, Nat.cast_one]
    have hdiff1 : (n : ℝ) + 1 - n = 1 := by ring
    have hdiff2 : (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 := by ring
    rw [hdiff1, mul_one] at h1
    rw [hdiff2, mul_one] at h2
    have h2' : ((k : ℝ) + 1) * ((n : ℝ) + 1) ^ k ≤
        ((n : ℝ) + 1 + 1) ^ (k + 1) - ((n : ℝ) + 1) ^ (k + 1) := by
      have heq : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rwa [heq]
    constructor <;> linarith [ih.1, ih.2]

/-- **Theorem 3**: for every positive integer `k`, as
`n → ∞`,
`S(n, k) ≈ k (n+1)^(k+1) / 2 * ∑_{r=0}^{⌊k/2⌋}
  (-1)^r / ((k - r)(2r + 1)) * C(k - r, r) / C(2r, r)`,
with `≈` read as asymptotic equivalence (ratio tending
to `1`), as in the paper's proof of Theorem 4; the
difference of the two sides is not `o(1)`.

Source: Peiran Ding, Yanjun Zhu and Lei Wang, "A New
Formula for the Sum of Integer Powers Based on
Elementary Matrix Theory", INTEGERS 25 (2025), Article A98, Theorem 3
(`integers-2025-A98-thm-3`). -/
public theorem sum_pow_isEquivalent (k : ℕ) (hk : 1 ≤ k) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k)
      (fun n : ℕ => (k : ℝ) * ((n : ℝ) + 1) ^ (k + 1) / 2 *
        ∑ r ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ r / (((k - r : ℕ) : ℝ) * (2 * r + 1)) *
            ((Nat.choose (k - r) r : ℝ) /
              (Nat.choose (2 * r) r : ℝ))) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsum_cast :
      ∑ r ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ r / (((k - r : ℕ) : ℝ) * (2 * r + 1)) *
            ((Nat.choose (k - r) r : ℝ) / (Nat.choose (2 * r) r : ℝ)) =
        2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    have hq := congrArg (Rat.cast (K := ℝ)) (sum_choose_div_choose_eq k)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_neg, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at hq
    rw [← hq]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [div_eq_mul_inv]
    ring
  have hrhs_eq : ∀ n : ℕ,
      (k : ℝ) * ((n : ℝ) + 1) ^ (k + 1) / 2 *
        ∑ r ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ r / (((k - r : ℕ) : ℝ) * (2 * r + 1)) *
            ((Nat.choose (k - r) r : ℝ) / (Nat.choose (2 * r) r : ℝ)) =
        ((n : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1) := fun n => by
    rw [hsum_cast]
    have hmul :
        (k : ℝ) * ((n : ℝ) + 1) ^ (k + 1) / 2 * (2 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ((k : ℝ) + 1) = ((n : ℝ) + 1) ^ (k + 1) := by
      have h1 : (k : ℝ) * ((n : ℝ) + 1) ^ (k + 1) / 2 * (2 / ((k : ℝ) * ((k : ℝ) + 1))) *
          ((k : ℝ) + 1) =
          (((k : ℝ) * ((k : ℝ) + 1)) / ((k : ℝ) * ((k : ℝ) + 1))) *
            ((n : ℝ) + 1) ^ (k + 1) := by ring
      rw [h1, div_self (mul_ne_zero hk0 hk1), one_mul]
    exact (eq_div_iff hk1).mpr hmul
  have hv_ne : ∀ᶠ n : ℕ in Filter.atTop,
      ((k : ℝ) * ((n : ℝ) + 1) ^ (k + 1) / 2 *
        ∑ r ∈ Finset.range (k / 2 + 1),
          (-1 : ℝ) ^ r / (((k - r : ℕ) : ℝ) * (2 * r + 1)) *
            ((Nat.choose (k - r) r : ℝ) / (Nat.choose (2 * r) r : ℝ))) ≠ 0 :=
    Filter.Eventually.of_forall fun n => by
      rw [hrhs_eq n]
      positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv_ne]
  have hbase : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ (k + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hfrac : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simp only [sub_zero] at h
      refine h.congr fun n => ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [eq_div_iff hn1, sub_mul, one_mul, div_mul_cancel₀ _ hn1]
      ring
    simpa only [one_pow] using hfrac.pow (k + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hbase tendsto_const_nhds
    (fun n => ?_) (fun n => ?_)
  · rw [Pi.div_apply, hrhs_eq n]
    have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ (k + 1) := by positivity
    have hdiv :
        (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) / (((n : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1)) =
          (((k : ℝ) + 1) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) / ((n : ℝ) + 1) ^ (k + 1) := by
      rw [div_div_eq_mul_div, mul_comm]
    rw [hdiv, div_pow]
    exact div_le_div_of_nonneg_right (sum_pow_bounds k n).1 hn1.le
  · rw [Pi.div_apply, hrhs_eq n]
    have hn1 : (0 : ℝ) < ((n : ℝ) + 1) ^ (k + 1) := by positivity
    have hdiv :
        (∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) / (((n : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1)) =
          (((k : ℝ) + 1) * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k) / ((n : ℝ) + 1) ^ (k + 1) := by
      rw [div_div_eq_mul_div, mul_comm]
    rw [hdiv]
    exact (div_le_one hn1).mpr (sum_pow_bounds k n).2

end MathlibExt.LinearAlgebra.PowerSumMatrixWanted
