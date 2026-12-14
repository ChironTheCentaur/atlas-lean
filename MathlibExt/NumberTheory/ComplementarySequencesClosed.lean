/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.NthRoot.Defs
public import MathlibExt.NumberTheory.ComplementarySequences
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.AscFactorialBounds

/-!
# Closed formulas for complementary sequences

Proves all 4 remaining wanted results from Chai Wah Wu (2025) in
`WantedExt.NumberTheory.ComplementarySequencesWanted`:

1. `nthNonValue_secondPolygonal` (Theorem 7, Equation (5))
2. `nthNonValue_sumPow` (Theorem 10, third equivalent form)
3. `nthNonValue_simplex_le_fifteen` (Corollary 5)
4. `nthNonValue_simplex` (Theorem 12, Equation (9))

## References

* Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025), Article A95.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem nthNonValue_of_gap {f : ℕ → ℕ} (hf : StrictMono f) (h0 : f 0 = 0)
    {n t : ℕ} (hlo : f t < n + t) (hhi : n + t < f (t + 1)) :
    nthNonValue f n = n + t := by
  classical
  let p := fun x => 0 < x ∧ ∀ m, 1 ≤ m → f m ≠ x
  have hmem : p (n + t) := by
    refine ⟨Nat.zero_lt_of_lt hlo, fun m _ => ?_⟩
    rcases le_or_gt m t with hm | hm
    · exact ((hf.monotone hm).trans_lt hlo).ne
    · exact (hhi.trans_le (hf.monotone hm)).ne'
  let vals := (range (t + 1)).image f
  have hsub : vals ⊆ range (n + t) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr ((hf.monotone (Nat.le_of_lt_succ (mem_range.mp hm))).trans_lt hlo)
  have hfilter : (range (n + t)).filter p = range (n + t) \ vals := by
    ext x
    simp only [mem_filter, mem_sdiff, mem_range, vals, mem_image]
    refine and_congr_right fun hx => ⟨fun hp ⟨m, _, he⟩ => ?_, fun hv => ?_⟩
    · cases m with
      | zero => exact hp.1.ne' (h0 ▸ he).symm
      | succ m => exact hp.2 _ (by omega) he
    · refine ⟨Nat.pos_of_ne_zero (fun he => hv ⟨0, by omega, h0.trans he.symm⟩), ?_⟩
      intro m _ he
      apply hv
      exact ⟨m, hf.lt_iff_lt.mp (he ▸ hx.trans hhi), he⟩
  have hcount : Nat.count p (n + t) = n - 1 := by
    rw [Nat.count_eq_card_filter_range, hfilter, card_sdiff_of_subset hsub, card_range]
    simp only [vals, card_image_of_injective _ hf.injective, card_range]
    omega
  change Nat.nth p (n - 1) = n + t
  rw [← hcount, Nat.nth_count hmem]

/-- **Formula for the non-second-polygonal numbers.** Let $k > 5$, and for $j \ge 1$ let
$S(k, j) = ((k - 2) j^2 + (k - 4) j)/2$ be the second $k$-gonal numbers. For every integer
$n \ge 1$, put $s = \lfloor \sqrt{2n/(k - 2)} \rfloor$. Then the $n$-th positive integer that is
not of the form $S(k, j)$ with $j \ge 1$ equals $n + s$ if $(k - 2) s (s + 1) < 2n + 4s$, and
$n + s - 1$ otherwise.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Theorem 7, Equation (5). -/
public theorem nthNonValue_secondPolygonal (k : ℕ) (hk : 5 < k) (n : ℕ) (hn : 1 ≤ n) :
    let s := Nat.sqrt (2 * n / (k - 2))
    nthNonValue (fun j => ((k - 2) * j ^ 2 + (k - 4) * j) / 2) n =
      if (k - 2) * s * (s + 1) < 2 * n + 4 * s then n + s else n + s - 1 := by
  intro s
  let a := k - 2
  have ha : 4 ≤ a := by omega
  have ha2 : k - 4 = a - 2 := by omega
  let f (j : ℕ) := (a * j ^ 2 + (a - 2) * j) / 2
  have hf_eq : (fun j => ((k - 2) * j ^ 2 + (k - 4) * j) / 2) = f := by
    ext j
    simp only [f, a, ha2]
  rw [hf_eq]
  change nthNonValue f n = if a * s * (s + 1) < 2 * n + 4 * s then n + s else n + s - 1
  have hzero : f 0 = 0 := by simp [f]
  have hdouble (j : ℕ) : 2 * f j = a * j ^ 2 + (a - 2) * j := by
    have hdiv : 2 ∣ a * j ^ 2 + (a - 2) * j := by
      have heq : a * j ^ 2 + (a - 2) * j = (a - 2) * (j * (j + 1)) + 2 * j ^ 2 := by
        zify [show 2 ≤ a by omega]
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one j) _) (dvd_mul_right 2 _)
    exact Nat.mul_div_cancel' hdiv
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h1 := hdouble j
    have h2 := hdouble (j + 1)
    have hlt : a * j ^ 2 + (a - 2) * j < a * (j + 1) ^ 2 + (a - 2) * (j + 1) := by
      zify [show 2 ≤ a by omega]
      nlinarith
    omega
  have ha_pos : 0 < a := by omega
  have hsqlo : a * s * s ≤ 2 * n := by
    rw [mul_assoc, mul_comm a]
    exact (Nat.le_div_iff_mul_le ha_pos).mp (Nat.sqrt_le _)
  have hsqhi : 2 * n < a * (s + 1) * (s + 1) := by
    rw [mul_assoc, mul_comm a]
    exact (Nat.div_lt_iff_lt_mul ha_pos).mp (Nat.lt_succ_sqrt _)
  split_ifs with h
  · apply nthNonValue_of_gap hmono hzero
    · have h1 := hdouble s
      have hsub : a * s ^ 2 + (a - 2) * s + 2 * s = a * s * (s + 1) := by
        zify [show 2 ≤ a by omega]
        ring
      omega
    · have h2 := hdouble (s + 1)
      have hbound : 2 * n + 2 * s < a * (s + 1) ^ 2 + (a - 2) * (s + 1) := by
        zify [show 2 ≤ a by omega] at hsqhi ha ⊢
        nlinarith
      omega
  · have hs_pos : 1 ≤ s := by
      by_contra hs0
      have hs0' : s = 0 := by omega
      rw [hs0'] at h
      omega
    obtain ⟨j, hj⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    rw [hj] at hsqlo h ⊢
    rw [show n + (j + 1) - 1 = n + j by omega]
    apply nthNonValue_of_gap hmono hzero
    · have h1 := hdouble j
      have hbound : a * j ^ 2 + (a - 2) * j < 2 * n + 2 * j := by
        zify [show 2 ≤ a by omega] at hsqlo ha ⊢
        nlinarith
      omega
    · have h2 := hdouble (j + 1)
      have hsub : a * (j + 1) ^ 2 + (a - 2) * (j + 1) + 2 * (j + 1) =
          a * (j + 1) * (j + 1 + 1) := by
        zify [show 2 ≤ a by omega]
        ring
      omega

private theorem pow_succ_step_extra (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : 1 ≤ j) :
    (j + 1) ^ (k + 1) + (k + 1) ≤ j ^ (k + 1) + (k + 1) * (j + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    change (j + 1) ^ 3 + 3 ≤ j ^ 3 + 3 * (j + 1) ^ 2
    zify
    nlinarith
  | succ k hk ih =>
    have hmul := Nat.mul_le_mul_right (j + 1) ih
    have hlt : j ^ (k + 1) ≤ (j + 1) ^ (k + 1) := Nat.pow_le_pow_left (Nat.le_succ j) _
    have hlin : k + 2 ≤ (k + 1) * (j + 1) := by nlinarith
    have h1 : ((j + 1) ^ (k + 1) + (k + 1)) * (j + 1) =
        (j + 1) ^ (k + 2) + (k + 1) * (j + 1) := by ring
    have h2 : (j ^ (k + 1) + (k + 1) * (j + 1) ^ k) * (j + 1) =
        j ^ (k + 2) + j ^ (k + 1) + (k + 1) * (j + 1) ^ (k + 1) := by ring
    rw [h1, h2] at hmul
    have h3 : (k + 2) * (j + 1) ^ (k + 1) =
        (k + 1) * (j + 1) ^ (k + 1) + (j + 1) ^ (k + 1) := by ring
    change (j + 1) ^ (k + 2) + (k + 2) ≤ j ^ (k + 2) + (k + 2) * (j + 1) ^ (k + 1)
    omega

/-- **Integers missed by the sums $1^k + \dots + j^k$.** Let $k > 1$ and $n \ge 1$ be integers,
and let $h = \lfloor ((k+1)n)^{1/(k+1)} \rfloor$. Then the $n$-th smallest positive integer that
is not of the form $\sum_{i=1}^{j} i^k$ with $j \ge 1$ is $n + h - 1$ if
$n \le \sum_{i=1}^{h} (i^k - 1)$, and $n + h$ otherwise.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Theorem 10 (third equivalent form). -/
public theorem nthNonValue_sumPow (k : ℕ) (hk : 1 < k) (n : ℕ) (hn : 1 ≤ n) :
    let h := Nat.nthRoot (k + 1) ((k + 1) * n)
    nthNonValue (fun j => ∑ i ∈ Finset.Icc 1 j, i ^ k) n =
      if n ≤ ∑ i ∈ Finset.Icc 1 h, (i ^ k - 1) then n + h - 1 else n + h := by
  intro h
  let S (j : ℕ) := ∑ i ∈ Finset.Icc 1 j, i ^ k
  have hS (j : ℕ) : S (j + 1) = S j + (j + 1) ^ k :=
    Finset.sum_Icc_succ_top (by omega) _
  have hsub (j : ℕ) : (∑ i ∈ Finset.Icc 1 j, (i ^ k - 1)) + j = S j := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega), hS]
      have hpow : 1 ≤ (j + 1) ^ k := Nat.one_le_pow k (j + 1) (by omega)
      omega
  have hlower (j : ℕ) : (k + 1) * S j + 1 ≤ (j + 1) ^ (k + 1) := by
    induction j with
    | zero => simp [S]
    | succ j ih =>
      rw [hS, Nat.mul_add]
      have hstep : (j + 1) ^ (k + 1) + (k + 1) * (j + 1) ^ k ≤ (j + 1 + 1) ^ (k + 1) := by
        simpa using pow_add_mul_le_add_pow (R := ℕ) (a := j + 1) (b := 1)
          (Nat.zero_le _) (Nat.zero_le _) (k + 1)
      omega
  have hupper (j : ℕ) : (j + 1) ^ (k + 1) + (k + 1) * j ≤ (k + 1) * S (j + 1) := by
    induction j with
    | zero =>
      simp only [zero_add, S, Finset.Icc_self, Finset.sum_singleton, one_pow, mul_zero,
        add_zero, mul_one]
      omega
    | succ j ih =>
      rw [hS (j + 1), Nat.mul_add (k + 1) (S (j + 1))]
      have hstep := pow_succ_step_extra k (by omega) (j + 1) (by omega)
      have hlin : (k + 1) * (j + 1) = (k + 1) * j + (k + 1) := by ring
      omega
  have hk' : k + 1 ≠ 0 := by omega
  have hh : 1 ≤ h := by
    apply (Nat.le_nthRoot_iff hk').2
    simpa using Nat.mul_le_mul (hk.le.trans (Nat.le_succ k)) hn
  have hleft : S (h - 1) < n := by
    have hpow : h ^ (k + 1) ≤ (k + 1) * n := Nat.pow_nthRoot_le_iff.mpr (Or.inl hk')
    have hb := hlower (h - 1)
    rw [show h - 1 + 1 = h by omega] at hb
    exact lt_of_not_ge fun hc => by
      have := Nat.mul_le_mul_left (k + 1) hc
      omega
  have hright : n + h < S (h + 1) := by
    have hpow : (k + 1) * n < (h + 1) ^ (k + 1) := Nat.lt_pow_nthRoot_add_one hk' _
    have hb := hupper h
    have hmul : (k + 1) * (n + h) < (k + 1) * S (h + 1) := by
      rw [Nat.mul_add]
      omega
    exact (Nat.mul_lt_mul_left (by omega : 0 < k + 1)).mp hmul
  have hmono : StrictMono S := by
    apply strictMono_nat_of_lt_succ
    intro j
    rw [hS]
    have hpos : 1 ≤ (j + 1) ^ k := Nat.one_le_pow k (j + 1) (by omega)
    omega
  have hzero : S 0 = 0 := by simp [S]
  change nthNonValue S n = _
  have hsh := hsub h
  split_ifs with hnS
  · rw [show n + h - 1 = n + (h - 1) by omega]
    refine nthNonValue_of_gap hmono hzero (by omega) ?_
    rw [show h - 1 + 1 = h by omega]
    omega
  · exact nthNonValue_of_gap hmono hzero (by omega) hright

private theorem factorial_mul_simplex_eq_ascFactorial (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    k.factorial * (j + k - 1).choose k = j.ascFactorial k := by
  cases j with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hk
    simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),
      mul_zero]
    symm
    induction m with
    | zero => simp [Nat.ascFactorial]
    | succ m ih => rw [Nat.ascFactorial_succ, ih, mul_zero]
  | succ j =>
    have hasc : ∀ r : ℕ, j.factorial * (j + 1).ascFactorial r = (j + r).factorial := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.ascFactorial_succ, ← mul_assoc, mul_right_comm, ih,
          show j + 1 + r = j + r + 1 by omega, mul_comm, ← Nat.factorial_succ, Nat.add_assoc]
    have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ j + k by omega)
    rw [Nat.add_sub_cancel] at hch
    have heq : j.factorial * (k.factorial * (j + k).choose k) =
        j.factorial * (j + 1).ascFactorial k := by
      rw [hasc k, ← hch]
      ring
    have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j) heq
    simpa only [show j + 1 + k - 1 = j + k by omega] using hcancel

private theorem simplex_small_bounds_fin :
    ∀ k : Fin 16, 2 ≤ k.val → ∀ R : Fin 43, k.val.factorial < (R.val + 1) ^ k.val →
      k.val / 2 ≤ R.val + 1 ∧
      (k.val / 2 + 1 ≤ R.val →
        (R.val - k.val / 2).ascFactorial k.val <
          R.val ^ k.val + k.val.factorial * (R.val - k.val / 2)) ∧
      (R.val + 1) ^ k.val + k.val.factorial * (R.val + 2 - k.val / 2) ≤
        (R.val + 3 - k.val / 2).ascFactorial k.val := by
  decide

private theorem simplex_small_bounds (k R : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 15) (hR : R < 43)
    (hfac : k.factorial < (R + 1) ^ k) :
    k / 2 ≤ R + 1 ∧
    (k / 2 + 1 ≤ R →
      (R - k / 2).ascFactorial k < R ^ k + k.factorial * (R - k / 2)) ∧
    (R + 1) ^ k + k.factorial * (R + 2 - k / 2) ≤ (R + 3 - k / 2).ascFactorial k :=
  simplex_small_bounds_fin ⟨k, by omega⟩ hk ⟨R, hR⟩ hfac

private theorem simplex_large_const_fin :
    ∀ k : Fin 16, 3 ≤ k.val → 2 * (k.val - 1).factorial ≤ 44 ^ (k.val - 2) := by
  decide

private theorem simplex_large_const (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 15) :
    2 * (k - 1).factorial ≤ 44 ^ (k - 2) :=
  simplex_large_const_fin ⟨k, by omega⟩ hk

private theorem simplex_r0_le_fin :
    ∀ k : Fin 16, 2 ≤ k.val →
      (if Even k.val then (k.val ^ 2 + 6 - 4 * k.val) / 4
       else (k.val ^ 2 + 11 - 6 * k.val) / 4) ≤ 36 := by
  decide

private theorem simplex_r0_le (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 15) :
    (if Even k then (k ^ 2 + 6 - 4 * k) / 4 else (k ^ 2 + 11 - 6 * k) / 4) ≤ 36 :=
  simplex_r0_le_fin ⟨k, by omega⟩ hk

/-- **Formula for the non-simplex numbers when $k \le 15$.** Let $1 < k \le 15$. For every
integer $n \ge 1$, put $R = \lfloor (k!\, n)^{1/k} \rfloor$ and let
$t = n + R - \lfloor k/2 \rfloor$, an integer. Then the $n$-th positive integer that is not a
$k$-simplex number $\binom{j + k - 1}{k}$ with $j \ge 1$ equals $t + 2$ if
$\binom{R + \lceil k/2 \rceil + 1}{k} \le t + 1$; otherwise it equals $t$ if
$t < \binom{R + \lceil k/2 \rceil}{k}$, and $t + 1$ if not.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Corollary 5. -/
public theorem nthNonValue_simplex_le_fifteen (k : ℕ) (hk : 1 < k) (hk' : k ≤ 15) (n : ℕ)
    (hn : 1 ≤ n) :
    let R := Nat.nthRoot k (k.factorial * n)
    let t : ℤ := n + R - (k / 2 : ℕ)
    (nthNonValue (fun j => (j + k - 1).choose k) n : ℤ) =
      if ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 then t + 2
      else if t < ((R + (k + 1) / 2).choose k : ℤ) then t
      else t + 1 := by
  intro R t
  let f (j : ℕ) := (j + k - 1).choose k
  have hk_ne : k ≠ 0 := by omega
  have hRlo : R ^ k ≤ k.factorial * n := Nat.pow_nthRoot_le_iff.mpr (Or.inl hk_ne)
  have hRhi : k.factorial * n < (R + 1) ^ k := Nat.lt_pow_nthRoot_add_one hk_ne _
  have hfac_lt : k.factorial < (R + 1) ^ k := by
    have hle : k.factorial ≤ k.factorial * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hzero : f 0 = 0 := by
    simp only [f, Nat.zero_add]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hmono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro j
    have hpas : (j + 1 + k - 1).choose k =
        (j + k - 1).choose (k - 1) + (j + k - 1).choose k := by
      conv_lhs =>
        rw [show j + 1 + k - 1 = (j + k - 1) + 1 by omega,
          show k = (k - 1) + 1 by omega, Nat.choose_succ_succ]
      rw [show (k - 1).succ = k by omega, show k - 1 + 1 = k by omega]
    have hpos : 0 < (j + k - 1).choose (k - 1) := Nat.choose_pos (by omega)
    change (j + k - 1).choose k < (j + 1 + k - 1).choose k
    omega
  have hRmin : k / 2 ≤ R + 1 := by
    by_cases hR : R < 43
    · exact (simplex_small_bounds k R (by omega) hk' hR hfac_lt).1
    · omega
  let m : ℕ := R + 1 - k / 2
  have hm_eq : m + k - 1 = R + (k + 1) / 2 := by omega
  have hm1_eq : (m + 1) + k - 1 = R + (k + 1) / 2 + 1 := by omega
  have hfm : (R + (k + 1) / 2).choose k = f m := by simp only [f, hm_eq]
  have hfm1 : (R + (k + 1) / 2 + 1).choose k = f (m + 1) := by simp only [f, hm1_eq]
  have ht1 : t + 1 = ((n + m : ℕ) : ℤ) := by
    dsimp only [t, m]
    omega
  have ht2 : t + 2 = ((n + (m + 1) : ℕ) : ℤ) := by
    dsimp only [t, m]
    omega
  have hright : n + (m + 1) < f (m + 2) := by
    have hbound : (R + 1) ^ k + k.factorial * (m + 1) ≤ (m + 2).ascFactorial k := by
      by_cases hR : R < 43
      · have hsm := (simplex_small_bounds k R (by omega) hk' hR hfac_lt).2.2
        simpa only [m, show R + 2 - k / 2 = R + 1 - k / 2 + 1 by omega,
          show R + 3 - k / 2 = R + 1 - k / 2 + 2 by omega] using hsm
      · have hge : 43 ≤ R := by omega
        have hr0 : (if Even k then (k ^ 2 + 6 - 4 * k) / 4
            else (k ^ 2 + 11 - 6 * k) / 4) ≤ m + 2 := by
          have h36 := simplex_r0_le k (by omega) hk'
          omega
        have hasc := (ascFactorial_bounds_half k (m + 2) hr0).1
        rw [show m + 2 + k / 2 - 1 = R + 2 by omega] at hasc
        have hgap_pow : (R + 1) ^ k + k.factorial * (m + 1) ≤ (R + 2) ^ k := by
          rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
          · have hm_val : m + 1 = R + 1 := by omega
            rw [hm_val]
            norm_num [Nat.factorial]
            nlinarith
          · have hbern : (R + 1) ^ k + k * (R + 1) ^ (k - 1) ≤ (R + 2) ^ k := by
              simpa [show R + 1 + 1 = R + 2 by omega] using
                pow_add_mul_le_add_pow (R := ℕ) (a := R + 1) (b := 1)
                  (Nat.zero_le _) (Nat.zero_le _) k
            have hconst := simplex_large_const k (by omega) hk'
            have hpow_ge : 44 ^ (k - 2) ≤ (R + 1) ^ (k - 2) :=
              Nat.pow_le_pow_left (by omega) _
            have hfac_eq : k.factorial = k * (k - 1).factorial := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
              rw [show k - 1 + 1 = k by omega]
            have hm_le : m + 1 ≤ 2 * (R + 1) := by omega
            have hterm : k.factorial * (m + 1) ≤ k * (R + 1) ^ (k - 1) := by
              calc
                k.factorial * (m + 1) ≤ k.factorial * (2 * (R + 1)) :=
                  Nat.mul_le_mul_left _ hm_le
                _ = k * (2 * (k - 1).factorial) * (R + 1) := by rw [hfac_eq]; ring
                _ ≤ k * (44 ^ (k - 2)) * (R + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k hconst)
                _ ≤ k * (R + 1) ^ (k - 2) * (R + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k hpow_ge)
                _ = k * (R + 1) ^ (k - 1) := by
                  rw [mul_assoc, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
            omega
        exact hgap_pow.trans hasc
    rw [← factorial_mul_simplex_eq_ascFactorial k (by omega) (m + 2)] at hbound
    have hmul : k.factorial * (n + (m + 1)) < k.factorial * f (m + 2) := by
      rw [Nat.mul_add]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hRhi _) hbound
    exact (Nat.mul_lt_mul_left (Nat.factorial_pos k)).mp hmul
  rw [hfm, hfm1]
  change (nthNonValue f n : ℤ) = _
  split_ifs with h1 h2
  · rw [ht2]
    have h1' : f (m + 1) ≤ n + m := by
      rw [ht1] at h1
      exact_mod_cast h1
    exact_mod_cast nthNonValue_of_gap hmono hzero (by omega) hright
  · have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm0' : m = 0 := by omega
      have hf1 : f 1 = 1 := by
        simp only [f, show 1 + k - 1 = k by omega, Nat.choose_self]
      rw [hm0', zero_add, hf1, ht1, hm0', add_zero] at h1
      exact h1 (by exact_mod_cast hn)
    obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have ht0 : t = ((n + q : ℕ) : ℤ) := by
      rw [hq] at ht1
      omega
    have h2' : n + q < f (q + 1) := by
      rw [ht0, hq] at h2
      exact_mod_cast h2
    have hleft : f q < n + q := by
      cases q with
      | zero => simpa only [hzero, add_zero] using (show 0 < n by omega)
      | succ q =>
        have hq_val : q + 1 = R - k / 2 := by omega
        by_cases hR : R < 43
        · have hsm := (simplex_small_bounds k R (by omega) hk' hR hfac_lt).2.1 (by omega)
          rw [← hq_val, ← factorial_mul_simplex_eq_ascFactorial k (by omega) (q + 1)] at hsm
          have hmul : k.factorial * f (q + 1) < k.factorial * (n + (q + 1)) := by
            rw [Nat.mul_add]
            exact Nat.lt_of_lt_of_le hsm (Nat.add_le_add_right hRlo _)
          exact (Nat.mul_lt_mul_left (Nat.factorial_pos k)).mp hmul
        · have hr0 : (if Even k then (k ^ 2 + 6 - 4 * k) / 4
              else (k ^ 2 + 11 - 6 * k) / 4) ≤ q + 1 := by
            have h36 := simplex_r0_le k (by omega) hk'
            omega
          have hasc := (ascFactorial_bounds_half k (q + 1) hr0).2
          rw [show q + 1 + k / 2 = R by omega,
            ← factorial_mul_simplex_eq_ascFactorial k (by omega) (q + 1)] at hasc
          have hle : f (q + 1) ≤ n :=
            Nat.le_of_mul_le_mul_left (hasc.trans hRlo) (Nat.factorial_pos k)
          omega
    rw [ht0]
    exact_mod_cast nthNonValue_of_gap hmono hzero hleft h2'
  · rw [ht1]
    have h1' : n + m < f (m + 1) := by
      rw [ht1] at h1
      exact_mod_cast not_le.mp h1
    have h2' : f m < n + m := by
      have : (f m : ℤ) ≤ t := not_lt.mp h2
      omega
    exact_mod_cast nthNonValue_of_gap hmono hzero h2' h1'

/-- **Formula for the non-simplex numbers.** Let $k$ satisfy $1 < k \le 5$, $k = 7$ or $k = 9$.
For every integer $n \ge 1$, put $R = \lfloor (k!\, n)^{1/k} \rfloor$ and let
$t = n + R - \lfloor k/2 \rfloor$, an integer. Then the $n$-th positive integer that is not a
$k$-simplex number $\binom{j + k - 1}{k}$ with $j \ge 1$ equals $t + 2$ if
$\binom{R + \lceil k/2 \rceil + 1}{k} \le t + 1$; otherwise it equals $t$ if
$t < \binom{R + \lceil k/2 \rceil}{k}$, and $t + 1$ if not.

Source: Chai Wah Wu, *Algorithms for Complementary Sequences*, INTEGERS 25 (2025),
Article A95, Theorem 12, Equation (9). -/
public theorem nthNonValue_simplex (k : ℕ) (hk : 1 < k ∧ k ≤ 5 ∨ k = 7 ∨ k = 9) (n : ℕ)
    (hn : 1 ≤ n) :
    let R := Nat.nthRoot k (k.factorial * n)
    let t : ℤ := n + R - (k / 2 : ℕ)
    (nthNonValue (fun j => (j + k - 1).choose k) n : ℤ) =
      if ((R + (k + 1) / 2 + 1).choose k : ℤ) ≤ t + 1 then t + 2
      else if t < ((R + (k + 1) / 2).choose k : ℤ) then t
      else t + 1 :=
  nthNonValue_simplex_le_fifteen k (by omega) (by omega) n hn

end

end MetaMathlibExt
