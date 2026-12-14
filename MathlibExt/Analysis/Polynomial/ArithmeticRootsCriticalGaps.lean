/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Gaps between critical points of polynomials with equally spaced roots (Erdős Problem 1114)

This module proves Erdős Problem 1114 (originally resolved by E. Bálint, *Proof of a conjecture of
P. Erdős*, Mat. Lapok (1960), 33–40): for a polynomial `f(x) = ∏_{i=0}^m (x - (a + i d))` (`d > 0`)
whose roots form an arithmetic progression, the gaps between consecutive zeros of `f'` are
monotonically non-decreasing from the midpoint `a + m d / 2` outward toward the endpoints.

## Proof overview

1. By affine scaling `x = a + d t` and reflection `t ↦ m - t`, the theorem reduces to the right
   half of the standard polynomial `stdPoly m = ∏_{i=0}^m (X - i)`.
2. By Rolle's theorem and strict monotonicity of the logarithmic derivative
   `L_m(x) = ∑_{i=0}^m 1 / (x - i)` on each `(k, k + 1)`, the derivative `(stdPoly m)'` has
   exactly one root `r_k` in each open interval `(k, k + 1)` (`0 ≤ k < m`) and no other roots.
3. Using the Mittag-Leffler cotangent expansion
   `π cot(π x) = 1/x + ∑_{n ≥ 1} (1/(x - n) + 1/(x + n))`,
   we express `L_m(x) = π cot(π x) + H_m(x)` where
   `H_m(x) = ∑_{j ≥ 0} (1/(m + j + 1 - x) - 1/(x + j + 1))` is smooth on `(0, m)`.
4. Defining `K_m(x) = x - 1/2 - (1/π) arctan(H_m(x) / π)` on `(0, m)`, every critical point
   satisfies `K_m(r_k) = k` and `K_m(m / 2) = (m - 1) / 2`.
5. Telescoping bounds on `H_m`, `H_m'`, `H_m''` and a Cauchy–Schwarz bound on `H_m` show that
   `K_m'(x) > 0` on `(0, m)` and `K_m''(x) ≤ 0` on `(m / 2, m)`. Thus `K_m'` is positive and
   antitone on `[m / 2, m)`, and the Mean Value Theorem yields `r_k - r_{k-1} ≤ r_{k+1} - r_k`
   for every consecutive triple at or right of the midpoint (including the central gap when `m` is
   even).
-/

open Filter Topology Set

namespace MathlibExt.Analysis.Polynomial.ArithmeticRootsCriticalGaps

section StandardPoly

/-- The standard monic polynomial with roots `0, 1, …, m`. -/
private noncomputable def stdPoly (m : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (i : ℝ))

/-- The logarithmic derivative `∑_{i=0}^m (x - i)⁻¹` of `stdPoly m`. -/
private noncomputable def logDerivSum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (x - (i : ℝ))⁻¹

private lemma apPoly_eval_affine (a d : ℝ) (m : ℕ) (t : ℝ) :
    (∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))).eval
        (a + d * t) =
      d ^ (m + 1) * (stdPoly m).eval t := by
  simp only [stdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hpow : d ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), d := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

private lemma apPoly_deriv_isRoot_iff (a d : ℝ) (hd : 0 < d) (m : ℕ) (t : ℝ) :
    (∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))).derivative.IsRoot
        (a + d * t) ↔
      (stdPoly m).derivative.IsRoot t := by
  let p := ∏ i ∈ Finset.range (m + 1), (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))
  have h1 : HasDerivAt (fun u => p.eval (a + d * u)) (p.derivative.eval (a + d * t) * d) t := by
    have hlin : HasDerivAt (fun u : ℝ => a + d * u) d t := by
      simpa using (hasDerivAt_id t).const_mul d |>.const_add a
    exact (p.hasDerivAt (a + d * t)).comp t hlin
  have h2 : HasDerivAt (fun u => d ^ (m + 1) * (stdPoly m).eval u)
      (d ^ (m + 1) * (stdPoly m).derivative.eval t) t :=
    ((stdPoly m).hasDerivAt t).const_mul (d ^ (m + 1))
  have hfun : (fun u => p.eval (a + d * u)) = fun u => d ^ (m + 1) * (stdPoly m).eval u :=
    funext fun u => apPoly_eval_affine a d m u
  rw [hfun] at h1
  have heq : p.derivative.eval (a + d * t) * d = d ^ (m + 1) * (stdPoly m).derivative.eval t :=
    h1.unique h2
  simp only [Polynomial.IsRoot]
  have hd_ne : d ≠ 0 := hd.ne'
  have hdpow_ne : d ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hd_ne
  constructor
  · intro h
    rw [h, zero_mul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hdpow_ne
  · intro h
    rw [h, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_right hd_ne

private lemma stdPoly_eval_reflect (m : ℕ) (t : ℝ) :
    (stdPoly m).eval ((m : ℝ) - t) = (-1 : ℝ) ^ (m + 1) * (stdPoly m).eval t := by
  simp only [stdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hpow : (-1 : ℝ) ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), (-1 : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcast : ((m + 1 - 1 - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := by
    rw [show m + 1 - 1 - i = m - i by omega, Nat.cast_sub hi_le]
  rw [hcast]
  ring

private lemma stdPoly_deriv_isRoot_reflect (m : ℕ) (t : ℝ) :
    (stdPoly m).derivative.IsRoot ((m : ℝ) - t) ↔ (stdPoly m).derivative.IsRoot t := by
  have h1 : HasDerivAt (fun u => (stdPoly m).eval ((m : ℝ) - u))
      ((stdPoly m).derivative.eval ((m : ℝ) - t) * (-1)) t := by
    have hlin : HasDerivAt (fun u : ℝ => (m : ℝ) - u) (-1) t := by
      simpa using (hasDerivAt_const t (m : ℝ)).fun_sub (hasDerivAt_id t)
    exact ((stdPoly m).hasDerivAt ((m : ℝ) - t)).comp t hlin
  have h2 : HasDerivAt (fun u => (-1 : ℝ) ^ (m + 1) * (stdPoly m).eval u)
      ((-1 : ℝ) ^ (m + 1) * (stdPoly m).derivative.eval t) t :=
    ((stdPoly m).hasDerivAt t).const_mul ((-1 : ℝ) ^ (m + 1))
  have hfun : (fun u => (stdPoly m).eval ((m : ℝ) - u)) =
      fun u => (-1 : ℝ) ^ (m + 1) * (stdPoly m).eval u :=
    funext fun u => stdPoly_eval_reflect m u
  rw [hfun] at h1
  have heq := h1.unique h2
  simp only [Polynomial.IsRoot]
  have hne : ((-1 : ℝ) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    rw [h, zero_mul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hne
  · intro h
    rw [h, mul_zero] at heq
    linarith

private lemma stdPoly_eval_nat (m k : ℕ) (hk : k ≤ m) :
    (stdPoly m).eval (k : ℝ) = 0 := by
  simp only [stdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) (sub_self _)

private lemma stdPoly_eval_ne_zero {m : ℕ} {x : ℝ} (hx : ∀ i ∈ Finset.range (m + 1), x ≠ (i : ℝ)) :
    (stdPoly m).eval x ≠ 0 := by
  simp only [stdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hx i hi)

private lemma stdPoly_deriv_eval_eq (m : ℕ) (x : ℝ) :
    (stdPoly m).derivative.eval x =
      ∑ i ∈ Finset.range (m + 1),
        ∏ j ∈ (Finset.range (m + 1)).erase i, (x - (j : ℝ)) := by
  unfold stdPoly
  rw [Polynomial.derivative_prod_finset, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, mul_one]

private lemma stdPoly_deriv_eval_nat_ne_zero (m k : ℕ) (hk : k ≤ m) :
    (stdPoly m).derivative.eval (k : ℝ) ≠ 0 := by
  rw [stdPoly_deriv_eval_eq]
  have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [Finset.sum_eq_single k]
  · refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr fun h => hne (Nat.cast_injective h.symm)
  · intro i _ hik
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, hmem⟩) (sub_self _)
  · intro hk'; exact (hk' hmem).elim

private lemma stdPoly_deriv_eq_mul_logDerivSum {m : ℕ} {x : ℝ}
    (hx : ∀ i ∈ Finset.range (m + 1), x ≠ (i : ℝ)) :
    (stdPoly m).derivative.eval x = (stdPoly m).eval x * logDerivSum m x := by
  rw [stdPoly_deriv_eval_eq, logDerivSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : x - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (hx i hi)
  have hprod : (stdPoly m).eval x =
      (x - (i : ℝ)) * ∏ j ∈ (Finset.range (m + 1)).erase i, (x - (j : ℝ)) := by
    simp only [stdPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact (Finset.mul_prod_erase (Finset.range (m + 1)) (fun j => x - (j : ℝ)) hi).symm
  rw [hprod]
  field_simp [hne]

private lemma isRoot_imp_ne_nat {m : ℕ} {x : ℝ} (hr : (stdPoly m).derivative.IsRoot x) :
    ∀ i ∈ Finset.range (m + 1), x ≠ (i : ℝ) := by
  intro i hi heq
  subst heq
  exact stdPoly_deriv_eval_nat_ne_zero m i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hr

private lemma isRoot_imp_logDerivSum_eq_zero {m : ℕ} {x : ℝ}
    (hr : (stdPoly m).derivative.IsRoot x) : logDerivSum m x = 0 := by
  have hx := isRoot_imp_ne_nat hr
  have hprod := stdPoly_deriv_eq_mul_logDerivSum hx
  rw [hr.eq_zero] at hprod
  exact (mul_eq_zero.mp hprod.symm).resolve_left (stdPoly_eval_ne_zero hx)

private lemma isRoot_mem_Ioo {m : ℕ} {x : ℝ} (hr : (stdPoly m).derivative.IsRoot x) :
    0 < x ∧ x < (m : ℝ) := by
  have hlog := isRoot_imp_logDerivSum_eq_zero hr
  have hx := isRoot_imp_ne_nat hr
  have hne0 : x ≠ 0 := by simpa using hx 0 (Finset.mem_range.mpr (Nat.succ_pos m))
  have hnem : x ≠ (m : ℝ) := hx m (Finset.mem_range.mpr (Nat.lt_succ_self m))
  constructor
  · by_contra hle
    push Not at hle
    have hlt : x < 0 := lt_of_le_of_ne hle hne0
    have hneg : logDerivSum m x < 0 := by
      refine Finset.sum_neg (fun i _ => inv_neg''.mpr ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    linarith
  · by_contra hge
    push Not at hge
    have hgt : (m : ℝ) < x := lt_of_le_of_ne hge hnem.symm
    have hpos : 0 < logDerivSum m x := by
      refine Finset.sum_pos (fun i hi => inv_pos.mpr ?_)
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
      have hi_le : (i : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      linarith
    linarith

private lemma logDerivSum_strictAntiOn_Ioo (m k : ℕ) (hk : k < m) :
    StrictAntiOn (logDerivSum m) (Ioo (k : ℝ) ((k : ℝ) + 1)) := by
  intro x hx y hy hxy
  refine Finset.sum_lt_sum (fun i _ => ?_)
    ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
  · by_cases hi : i ≤ k
    · have hi' : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi
      exact le_of_lt (inv_strictAnti₀ (by linarith [hx.1]) (by linarith))
    · have hi' : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ i)
      have hx' : x - (i : ℝ) < 0 := by linarith [hx.2]
      have hy' : y - (i : ℝ) < 0 := by linarith [hy.2]
      have hpos : 0 < (i : ℝ) - y := by linarith
      have hlt : (i : ℝ) - y < (i : ℝ) - x := by linarith
      have hinv := inv_strictAnti₀ hpos hlt
      have heqx : (x - (i : ℝ))⁻¹ = -((i : ℝ) - x)⁻¹ := by rw [← inv_neg, neg_sub]
      have heqy : (y - (i : ℝ))⁻¹ = -((i : ℝ) - y)⁻¹ := by rw [← inv_neg, neg_sub]
      linarith
  · exact inv_strictAnti₀ (by linarith [hx.1]) (by linarith)

private lemma exists_unique_crit_in_Ioo (m k : ℕ) (hk : k < m) :
    ∃! r : ℝ, r ∈ Ioo (k : ℝ) ((k : ℝ) + 1) ∧ (stdPoly m).derivative.IsRoot r := by
  have hcont : ContinuousOn (fun x => (stdPoly m).eval x) (Icc (k : ℝ) ((k : ℝ) + 1)) :=
    fun x _ => ((stdPoly m).hasDerivAt x).continuousAt.continuousWithinAt
  have heq : (stdPoly m).eval (k : ℝ) = (stdPoly m).eval ((k : ℝ) + 1) := by
    rw [stdPoly_eval_nat m k (le_of_lt hk),
      show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      stdPoly_eval_nat m (k + 1) hk]
  obtain ⟨r, hr_mem, hr_deriv⟩ := exists_deriv_eq_zero (by linarith : (k : ℝ) < (k : ℝ) + 1)
    hcont heq
  have hr_root : (stdPoly m).derivative.IsRoot r := by
    simpa only [Polynomial.IsRoot, ((stdPoly m).hasDerivAt r).deriv] using hr_deriv
  refine ⟨r, ⟨hr_mem, hr_root⟩, ?_⟩
  rintro r' ⟨hr'_mem, hr'_root⟩
  have hanti := logDerivSum_strictAntiOn_Ioo m k hk
  have hr_log : logDerivSum m r = 0 := isRoot_imp_logDerivSum_eq_zero hr_root
  have hr'_log : logDerivSum m r' = 0 := isRoot_imp_logDerivSum_eq_zero hr'_root
  rcases lt_trichotomy r' r with hlt | heq' | hgt
  · linarith [hanti hr'_mem hr_mem hlt]
  · exact heq'
  · linarith [hanti hr_mem hr'_mem hgt]

/-- The unique critical point of `stdPoly m` in `(k, k + 1)` for `k < m` (and `0` otherwise). -/
private noncomputable def critPt (m k : ℕ) : ℝ :=
  if hk : k < m then (exists_unique_crit_in_Ioo m k hk).choose else 0

private lemma critPt_mem_Ioo {m k : ℕ} (hk : k < m) :
    critPt m k ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := by
  unfold critPt
  split_ifs
  exact (exists_unique_crit_in_Ioo m k hk).choose_spec.1.1

private lemma critPt_isRoot {m k : ℕ} (hk : k < m) :
    (stdPoly m).derivative.IsRoot (critPt m k) := by
  unfold critPt
  split_ifs
  exact (exists_unique_crit_in_Ioo m k hk).choose_spec.1.2

private lemma eq_critPt_of_isRoot {m k : ℕ} (hk : k < m) {x : ℝ}
    (hx : x ∈ Ioo (k : ℝ) ((k : ℝ) + 1)) (hr : (stdPoly m).derivative.IsRoot x) :
    x = critPt m k := by
  unfold critPt
  split_ifs
  exact (exists_unique_crit_in_Ioo m k hk).choose_spec.2 x ⟨hx, hr⟩

private lemma exists_index_of_isRoot {m : ℕ} {x : ℝ} (hr : (stdPoly m).derivative.IsRoot x) :
    ∃ k < m, x = critPt m k := by
  have ⟨hx0, hxm⟩ := isRoot_mem_Ioo hr
  let k := Nat.floor x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx0.le
  have hlt_succ : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hk_lt_m : k < m := by
    by_contra hge
    push Not at hge
    have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hge
    linarith
  have hne_k : x ≠ (k : ℝ) := isRoot_imp_ne_nat hr k (Finset.mem_range.mpr (by omega))
  have hk_lt : (k : ℝ) < x := lt_of_le_of_ne hk_le hne_k.symm
  exact ⟨k, hk_lt_m, eq_critPt_of_isRoot hk_lt_m ⟨hk_lt, hlt_succ⟩ hr⟩

private lemma critPt_strictMono {m i j : ℕ} (hi : i < m) (hj : j < m) (hij : i < j) :
    critPt m i < critPt m j := by
  have h1 := (critPt_mem_Ioo hi).2
  have h2 := (critPt_mem_Ioo hj).1
  have h3 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
  linarith

private lemma critPt_reflect {m k : ℕ} (hk : k < m) :
    critPt m (m - 1 - k) = (m : ℝ) - critPt m k := by
  have hk' : m - 1 - k < m := by omega
  have hmem := critPt_mem_Ioo hk
  have hroot := (stdPoly_deriv_isRoot_reflect m (critPt m k)).mpr (critPt_isRoot hk)
  have hcast : ((m - 1 - k : ℕ) : ℝ) = (m : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hmem' : (m : ℝ) - critPt m k ∈ Ioo ((m - 1 - k : ℕ) : ℝ) (((m - 1 - k : ℕ) : ℝ) + 1) := by
    rw [hcast]
    constructor <;> linarith [hmem.1, hmem.2]
  exact (eq_critPt_of_isRoot hk' hmem' hroot).symm

end StandardPoly

section TailFunction

/-- The smooth tail `H_m(x) = ∑_{j=0}^∞ (1 / (m + j + 1 - x) - 1 / (x + j + 1))`. -/
private noncomputable def tailH (m : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (((m : ℝ) + (j : ℝ) + 1 - x)⁻¹ - (x + (j : ℝ) + 1)⁻¹)

/-- The first derivative `H_m'(x) = ∑_{j=0}^∞ (1 / (m + j + 1 - x)^2 + 1 / (x + j + 1)^2)`. -/
private noncomputable def tailH' (m : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, ((((m : ℝ) + (j : ℝ) + 1 - x) ^ 2)⁻¹ + ((x + (j : ℝ) + 1) ^ 2)⁻¹)

/-- The second derivative `H_m''(x) = ∑_{j=0}^∞ (2 / (m + j + 1 - x)^3 - 2 / (x + j + 1)^3)`. -/
private noncomputable def tailH'' (m : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, (2 / ((m : ℝ) + (j : ℝ) + 1 - x) ^ 3 - 2 / (x + (j : ℝ) + 1) ^ 3)

private lemma summable_inv_add_one_sq : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simp [Real.summable_nat_pow_inv]
  have h' := (summable_nat_add_iff 1).mpr h
  simpa only [Nat.cast_add, Nat.cast_one] using h'

private lemma summable_inv_add_one_cube : Summable (fun j : ℕ => (((j : ℝ) + 1) ^ 3)⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) := by
    simp [Real.summable_nat_pow_inv]
  have h' := (summable_nat_add_iff 1).mpr h
  simpa only [Nat.cast_add, Nat.cast_one] using h'

private lemma summable_inv_sq_shift {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => ((a + (j : ℝ) + 1) ^ 2)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) summable_inv_add_one_sq
  have hle : (j : ℝ) + 1 ≤ a + (j : ℝ) + 1 := by linarith
  exact inv_anti₀ (by positivity) (sq_le_sq' (by linarith) hle)

private lemma summable_tailH {m : ℕ} {x : ℝ} (hx0 : 0 < x) (hxm : x < (m : ℝ)) :
    Summable (fun j : ℕ => (((m : ℝ) + (j : ℝ) + 1 - x)⁻¹ - (x + (j : ℝ) + 1)⁻¹)) := by
  refine Summable.of_norm_bounded (summable_inv_add_one_sq.mul_left |2 * x - (m : ℝ)|) fun j => ?_
  have h1 : 0 < (m : ℝ) + (j : ℝ) + 1 - x := by linarith
  have h2 : 0 < x + (j : ℝ) + 1 := by linarith
  have hdiff : ((m : ℝ) + (j : ℝ) + 1 - x)⁻¹ - (x + (j : ℝ) + 1)⁻¹ =
      (2 * x - (m : ℝ)) / (((m : ℝ) + (j : ℝ) + 1 - x) * (x + (j : ℝ) + 1)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos h1 h2), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hle1 : (j : ℝ) + 1 ≤ (m : ℝ) + (j : ℝ) + 1 - x := by linarith
  have hle2 : (j : ℝ) + 1 ≤ x + (j : ℝ) + 1 := by linarith
  have hmul : ((j : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + (j : ℝ) + 1 - x) * (x + (j : ℝ) + 1) := by
    rw [sq]; exact mul_le_mul hle1 hle2 (by positivity) h1.le
  exact inv_anti₀ (by positivity) hmul

private lemma tailH_midpoint (m : ℕ) : tailH m ((m : ℝ) / 2) = 0 := by
  unfold tailH
  have hzero : (fun j : ℕ => (((m : ℝ) + (j : ℝ) + 1 - (m : ℝ) / 2)⁻¹ -
      ((m : ℝ) / 2 + (j : ℝ) + 1)⁻¹)) = fun _ => (0 : ℝ) := by
    funext j
    have heq : (m : ℝ) + (j : ℝ) + 1 - (m : ℝ) / 2 = (m : ℝ) / 2 + (j : ℝ) + 1 := by ring
    rw [heq, sub_self]
  rw [hzero, tsum_zero]

private lemma hasDerivAt_tailH {m : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (m : ℝ)) :
    HasDerivAt (tailH m) (tailH' m x) x := by
  have hm : (0 : ℝ) < (m : ℝ) := lt_trans hx.1 hx.2
  have hmid : (m : ℝ) / 2 ∈ Ioo (0 : ℝ) (m : ℝ) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun j : ℕ => fun z : ℝ => (((m : ℝ) + (j : ℝ) + 1 - z)⁻¹ - (z + (j : ℝ) + 1)⁻¹))
    (g' := fun j : ℕ => fun z : ℝ =>
      ((((m : ℝ) + (j : ℝ) + 1 - z) ^ 2)⁻¹ + ((z + (j : ℝ) + 1) ^ 2)⁻¹))
    (u := fun j : ℕ => 2 * (((j : ℝ) + 1) ^ 2)⁻¹)
    (summable_inv_add_one_sq.mul_left 2) isOpen_Ioo isPreconnected_Ioo
    (fun j y hy => by
      have h1 : (m : ℝ) + (j : ℝ) + 1 - y ≠ 0 := by linarith [hy.2]
      have h2 : y + (j : ℝ) + 1 ≠ 0 := by linarith [hy.1]
      have hd1 : HasDerivAt (fun z : ℝ => ((m : ℝ) + (j : ℝ) + 1 - z)⁻¹)
          ((((m : ℝ) + (j : ℝ) + 1 - y) ^ 2)⁻¹) y := by
        have hl : HasDerivAt (fun z : ℝ => (m : ℝ) + (j : ℝ) + 1 - z) (-1) y := by
          simpa using (hasDerivAt_const y ((m : ℝ) + (j : ℝ) + 1)).fun_sub (hasDerivAt_id y)
        simpa [one_div] using hl.fun_inv h1
      have hd2 : HasDerivAt (fun z : ℝ => (z + (j : ℝ) + 1)⁻¹)
          (-(((y + (j : ℝ) + 1) ^ 2)⁻¹)) y := by
        have hl : HasDerivAt (fun z : ℝ => z + (j : ℝ) + 1) 1 y := by
          simpa using ((hasDerivAt_id y).add_const (j : ℝ)).add_const 1
        simpa [neg_div, one_div] using hl.fun_inv h2
      simpa [sub_neg_eq_add] using hd1.fun_sub hd2)
    (fun j y hy => by
      have h1 : (j : ℝ) + 1 ≤ (m : ℝ) + (j : ℝ) + 1 - y := by linarith [hy.2]
      have h2 : (j : ℝ) + 1 ≤ y + (j : ℝ) + 1 := by linarith [hy.1]
      have hpos : 0 ≤ (((m : ℝ) + (j : ℝ) + 1 - y) ^ 2)⁻¹ + ((y + (j : ℝ) + 1) ^ 2)⁻¹ := by
        positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hpos]
      have hb1 : (((m : ℝ) + (j : ℝ) + 1 - y) ^ 2)⁻¹ ≤ (((j : ℝ) + 1) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (sq_le_sq' (by linarith) h1)
      have hb2 : ((y + (j : ℝ) + 1) ^ 2)⁻¹ ≤ (((j : ℝ) + 1) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (sq_le_sq' (by linarith) h2)
      linarith)
    hmid (summable_tailH hmid.1 hmid.2) hx

private lemma hasDerivAt_tailH' {m : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (m : ℝ)) :
    HasDerivAt (tailH' m) (tailH'' m x) x := by
  have hm : (0 : ℝ) < (m : ℝ) := lt_trans hx.1 hx.2
  have hmid : (m : ℝ) / 2 ∈ Ioo (0 : ℝ) (m : ℝ) := ⟨by linarith, by linarith⟩
  have hsum0 : Summable (fun j : ℕ =>
      ((((m : ℝ) + (j : ℝ) + 1 - (m : ℝ) / 2) ^ 2)⁻¹ +
        (((m : ℝ) / 2 + (j : ℝ) + 1) ^ 2)⁻¹)) :=
    ((summable_inv_sq_shift (a := (m : ℝ) / 2) (by linarith)).congr (fun j => by ring_nf)).add
      (summable_inv_sq_shift (a := (m : ℝ) / 2) (by linarith))
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun j : ℕ => fun z : ℝ =>
      ((((m : ℝ) + (j : ℝ) + 1 - z) ^ 2)⁻¹ + ((z + (j : ℝ) + 1) ^ 2)⁻¹))
    (g' := fun j : ℕ => fun z : ℝ =>
      (2 / ((m : ℝ) + (j : ℝ) + 1 - z) ^ 3 - 2 / (z + (j : ℝ) + 1) ^ 3))
    (u := fun j : ℕ => 4 * (((j : ℝ) + 1) ^ 3)⁻¹)
    (summable_inv_add_one_cube.mul_left 4) isOpen_Ioo isPreconnected_Ioo
    (fun j y hy => by
      have h1 : (m : ℝ) + (j : ℝ) + 1 - y ≠ 0 := by linarith [hy.2]
      have h2 : y + (j : ℝ) + 1 ≠ 0 := by linarith [hy.1]
      have hd1 : HasDerivAt (fun z : ℝ => (((m : ℝ) + (j : ℝ) + 1 - z) ^ 2)⁻¹)
          (2 / ((m : ℝ) + (j : ℝ) + 1 - y) ^ 3) y := by
        have hl : HasDerivAt (fun z : ℝ => (m : ℝ) + (j : ℝ) + 1 - z) (-1) y := by
          simpa using (hasDerivAt_const y ((m : ℝ) + (j : ℝ) + 1)).fun_sub (hasDerivAt_id y)
        have hsq : HasDerivAt (fun z : ℝ => ((m : ℝ) + (j : ℝ) + 1 - z) ^ 2)
            (2 * ((m : ℝ) + (j : ℝ) + 1 - y) * (-1)) y := by
          simpa using hl.fun_pow 2
        have hinv := hsq.inv (pow_ne_zero 2 h1)
        convert hinv using 1
        field_simp [h1]
      have hd2 : HasDerivAt (fun z : ℝ => ((z + (j : ℝ) + 1) ^ 2)⁻¹)
          (-(2 / (y + (j : ℝ) + 1) ^ 3)) y := by
        have hl : HasDerivAt (fun z : ℝ => z + (j : ℝ) + 1) 1 y := by
          simpa using ((hasDerivAt_id y).add_const (j : ℝ)).add_const 1
        have hsq : HasDerivAt (fun z : ℝ => (z + (j : ℝ) + 1) ^ 2)
            (2 * (y + (j : ℝ) + 1) * 1) y := by
          simpa using hl.fun_pow 2
        have hinv := hsq.inv (pow_ne_zero 2 h2)
        convert hinv using 1
        field_simp [h2]
      simpa [sub_eq_add_neg] using hd1.fun_add hd2)
    (fun j y hy => by
      have h1 : (j : ℝ) + 1 ≤ (m : ℝ) + (j : ℝ) + 1 - y := by linarith [hy.2]
      have h2 : (j : ℝ) + 1 ≤ y + (j : ℝ) + 1 := by linarith [hy.1]
      have hjp : 0 < (j : ℝ) + 1 := by positivity
      have hle1 : 2 / ((m : ℝ) + (j : ℝ) + 1 - y) ^ 3 ≤ 2 * (((j : ℝ) + 1) ^ 3)⁻¹ := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
        exact pow_le_pow_left₀ hjp.le h1 3
      have hle2 : 2 / (y + (j : ℝ) + 1) ^ 3 ≤ 2 * (((j : ℝ) + 1) ^ 3)⁻¹ := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
        exact pow_le_pow_left₀ hjp.le h2 3
      have hp1 : 0 < (m : ℝ) + (j : ℝ) + 1 - y := by linarith [hy.2]
      have hp2 : 0 < y + (j : ℝ) + 1 := by linarith [hy.1]
      rw [Real.norm_eq_abs]
      calc |2 / ((m : ℝ) + (j : ℝ) + 1 - y) ^ 3 - 2 / (y + (j : ℝ) + 1) ^ 3|
          ≤ |2 / ((m : ℝ) + (j : ℝ) + 1 - y) ^ 3| + |2 / (y + (j : ℝ) + 1) ^ 3| := abs_sub _ _
        _ = 2 / ((m : ℝ) + (j : ℝ) + 1 - y) ^ 3 + 2 / (y + (j : ℝ) + 1) ^ 3 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 4 * (((j : ℝ) + 1) ^ 3)⁻¹ := by linarith)
    hmid hsum0 hx

/-- Bridge from Mathlib's Mittag-Leffler cotangent expansion to `logDerivSum m x`. -/
private lemma logDerivSum_eq_cot_add_tailH {m : ℕ} {x : ℝ} (hx0 : 0 < x) (hxm : x < (m : ℝ))
    (hnotInt : ∀ n : ℤ, x ≠ (n : ℝ)) :
    logDerivSum m x = Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) + tailH m x := by
  have hxC : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    exact hnotInt n (Complex.ofReal_injective (by simpa using hn.symm))
  have hcot := tendsto_logDeriv_euler_cot_sub hxC
  have hcot_shift : Tendsto (fun N : ℕ =>
      (1 / (x : ℂ)) + ∑ n ∈ Finset.range (N + m), cotTerm (x : ℂ) n) atTop
      (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)))) := by
    have h1 := (hcot.comp (tendsto_add_atTop_nat m)).const_add (1 / (x : ℂ))
    simpa [add_sub_cancel] using h1
  have hcot_re : Tendsto (fun N : ℕ =>
      (1 / x) + ∑ n ∈ Finset.range (N + m), ((x - ((n : ℝ) + 1))⁻¹ + (x + ((n : ℝ) + 1))⁻¹))
      atTop (𝓝 (Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)))) := by
    have hre := (Complex.continuous_re.tendsto _).comp hcot_shift
    have hlim : (((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)))).re =
        Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) := by
      have hcast : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ))) =
          ((Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) : ℝ) : ℂ) := by
        rw [Complex.cot]
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
    rw [hlim] at hre
    refine hre.congr fun N => ?_
    dsimp only [Function.comp_apply, cotTerm]
    rw [Complex.add_re, Complex.re_sum]
    have h0 : (1 / (x : ℂ)).re = 1 / x := by
      rw [show (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : (1 / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1))) =
        (((x - ((n : ℝ) + 1))⁻¹ + (x + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by
      push_cast; simp [one_div]
    rw [hn, Complex.ofReal_re]
  have htail_lim : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N, (((m : ℝ) + (j : ℝ) + 1 - x)⁻¹ - (x + (j : ℝ) + 1)⁻¹))
      atTop (𝓝 (tailH m x)) :=
    (summable_tailH hx0 hxm).hasSum.tendsto_sum_nat
  have hrem_lim : Tendsto (fun N : ℕ =>
      ∑ r ∈ Finset.range m, (x + (N : ℝ) + (r : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _r ∈ Finset.range m, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun r _ => ?_
    have hinf : Tendsto (fun N : ℕ => x + (N : ℝ) + (r : ℝ) + 1) atTop atTop := by
      have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h1 := hnat.atTop_add (tendsto_const_nhds (x := x + (r : ℝ) + 1))
      refine h1.congr fun N => by ring
    exact tendsto_inv_atTop_zero.comp hinf
  have hpart : ∀ N : ℕ,
      (1 / x) + ∑ n ∈ Finset.range (N + m), ((x - ((n : ℝ) + 1))⁻¹ + (x + ((n : ℝ) + 1))⁻¹) =
        logDerivSum m x -
          (∑ j ∈ Finset.range N, (((m : ℝ) + (j : ℝ) + 1 - x)⁻¹ - (x + (j : ℝ) + 1)⁻¹)) +
          ∑ r ∈ Finset.range m, (x + (N : ℝ) + (r : ℝ) + 1)⁻¹ := by
    intro N
    rw [Finset.sum_add_distrib]
    have hsplit1 : ∑ n ∈ Finset.range (N + m), (x - ((n : ℝ) + 1))⁻¹ =
        ∑ n ∈ Finset.range m, (x - ((n : ℝ) + 1))⁻¹ +
          ∑ j ∈ Finset.range N, (x - ((m : ℝ) + (j : ℝ) + 1))⁻¹ := by
      rw [Nat.add_comm N m, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring_nf
    have hsplit2 : ∑ n ∈ Finset.range (N + m), (x + ((n : ℝ) + 1))⁻¹ =
        ∑ j ∈ Finset.range N, (x + (j : ℝ) + 1)⁻¹ +
          ∑ r ∈ Finset.range m, (x + (N : ℝ) + (r : ℝ) + 1)⁻¹ := by
      rw [Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring_nf
      · refine Finset.sum_congr rfl fun r _ => by push_cast; ring_nf
    have hlog : logDerivSum m x = 1 / x + ∑ n ∈ Finset.range m, (x - ((n : ℝ) + 1))⁻¹ := by
      unfold logDerivSum
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, one_div]
      ring
    have hneg : ∑ j ∈ Finset.range N, (x - ((m : ℝ) + (j : ℝ) + 1))⁻¹ =
        -(∑ j ∈ Finset.range N, ((m : ℝ) + (j : ℝ) + 1 - x)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← inv_neg, neg_sub]
    rw [hsplit1, hsplit2, hlog, hneg, Finset.sum_sub_distrib]
    ring
  have hcomb : Tendsto (fun N : ℕ =>
      (1 / x) + ∑ n ∈ Finset.range (N + m), ((x - ((n : ℝ) + 1))⁻¹ + (x + ((n : ℝ) + 1))⁻¹))
      atTop (𝓝 (logDerivSum m x - tailH m x + 0)) := by
    simp_rw [hpart]
    exact (tendsto_const_nhds.sub htail_lim).add hrem_lim
  have heq := tendsto_nhds_unique hcot_re hcomb
  linarith

end TailFunction

section TelescopingBounds

/-- Telescoping upper bound: `∑_{j ≥ 0} 1 / (a + j + 1)^2 ≤ 1 / (a + 1)^2 + 1 / (a + 3/2)`. -/
private lemma tsum_inv_sq_le_peeled {a : ℝ} (ha : 0 < a) :
    ∑' j : ℕ, ((a + (j : ℝ) + 1) ^ 2)⁻¹ ≤ ((a + 1) ^ 2)⁻¹ + (a + 3 / 2)⁻¹ := by
  have hsum := summable_inv_sq_shift ha
  have hpeel : ∑' j : ℕ, ((a + (j : ℝ) + 1) ^ 2)⁻¹ =
      ((a + 1) ^ 2)⁻¹ + ∑' j : ℕ, ((a + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ := by
    simpa [Nat.cast_zero, add_zero] using hsum.tsum_eq_zero_add
  rw [hpeel]
  gcongr
  have hsum_tail : Summable (fun j : ℕ => ((a + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hsum
  have hbd : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((a + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
      (a + 3 / 2)⁻¹ := by
    intro N
    have htele : ∑ j ∈ Finset.range N,
        ((a + (j : ℝ) + 3 / 2)⁻¹ - (a + ((j + 1 : ℕ) : ℝ) + 3 / 2)⁻¹) =
        (a + 3 / 2)⁻¹ - (a + (N : ℝ) + 3 / 2)⁻¹ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hterm : ∀ j ∈ Finset.range N, ((a + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹ ≤
        (a + (j : ℝ) + 3 / 2)⁻¹ - (a + ((j + 1 : ℕ) : ℝ) + 3 / 2)⁻¹ := by
      intro j _
      have hp1 : 0 < a + (j : ℝ) + 3 / 2 := by positivity
      have hp2 : 0 < a + ((j + 1 : ℕ) : ℝ) + 3 / 2 := by positivity
      have hdiff : (a + (j : ℝ) + 3 / 2)⁻¹ - (a + ((j + 1 : ℕ) : ℝ) + 3 / 2)⁻¹ =
          ((a + (j : ℝ) + 3 / 2) * (a + ((j + 1 : ℕ) : ℝ) + 3 / 2))⁻¹ := by
        field_simp [hp1.ne', hp2.ne']
        push_cast; ring
      rw [hdiff]
      refine inv_anti₀ (mul_pos hp1 hp2) ?_
      have hsq : (a + (j : ℝ) + 3 / 2) * (a + ((j + 1 : ℕ) : ℝ) + 3 / 2) =
          (a + ((j + 1 : ℕ) : ℝ) + 1) ^ 2 - 1 / 4 := by
        push_cast; ring
      linarith
    have hsum_le := Finset.sum_le_sum hterm
    rw [htele] at hsum_le
    have hpos : 0 ≤ (a + (N : ℝ) + 3 / 2)⁻¹ := by positivity
    linarith
  exact le_of_tendsto hsum_tail.hasSum.tendsto_sum_nat (Eventually.of_forall hbd)

/-- Polynomial-in-`X` upper bound: for `a > 0` and `X = (a + 1)⁻¹`,
`∑_{j ≥ 0} 1 / (a + j + 1)^2 ≤ X + (2 / 3) * X^2`. -/
private lemma tsum_inv_sq_le_poly {a : ℝ} (ha : 0 < a) :
    ∑' j : ℕ, ((a + (j : ℝ) + 1) ^ 2)⁻¹ ≤ (a + 1)⁻¹ + (2 / 3) * ((a + 1)⁻¹) ^ 2 := by
  have h1 := tsum_inv_sq_le_peeled ha
  set X := (a + 1)⁻¹
  have hX0 : 0 < X := by positivity
  have hX1 : X < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : (a + 3 / 2)⁻¹ ≤ X - (1 / 3) * X ^ 2 := by
    have ha_eq : a + 3 / 2 = X⁻¹ + 1 / 2 := by
      simp only [X, inv_inv]; ring
    rw [ha_eq]
    have hden : 0 < X⁻¹ + 1 / 2 := by positivity
    rw [inv_le_comm₀ hden (by nlinarith)]
    have hpos : 0 < X - (1 / 3) * X ^ 2 := by nlinarith
    rw [inv_le_iff_one_le_mul₀ hpos]
    have hEq : (X⁻¹ + 1 / 2) * (X - (1 / 3) * X ^ 2) - 1 = (1 / 6) * X * (1 - X) := by
      field_simp [hX0.ne']
      ring
    nlinarith
  have hsq : ((a + 1) ^ 2)⁻¹ = X ^ 2 := by simp [X, inv_pow]
  linarith

/-- Cauchy–Schwarz inequality for nonnegative `tsum`s. -/
private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {f g : ℕ → ℝ}
    (hf : Summable (fun j => f j ^ 2)) (hg : Summable (fun j => g j ^ 2))
    (hfg : Summable (fun j => f j * g j)) :
    (∑' j, f j * g j) ^ 2 ≤ (∑' j, f j ^ 2) * (∑' j, g j ^ 2) := by
  have hlimL : Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, f j * g j) ^ 2) atTop
      (𝓝 ((∑' j, f j * g j) ^ 2)) :=
    (hfg.hasSum.tendsto_sum_nat).pow 2
  have hlimR : Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range N, f j ^ 2) * (∑ j ∈ Finset.range N, g j ^ 2)) atTop
      (𝓝 ((∑' j, f j ^ 2) * (∑' j, g j ^ 2))) :=
    (hf.hasSum.tendsto_sum_nat).mul (hg.hasSum.tendsto_sum_nat)
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Eventually.of_forall fun N => Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g)

/-- Telescoping lower bound on `H_m''(x)` for `m / 2 < x < m`. -/
private lemma tailH''_ge_poly {m : ℕ} {x : ℝ} (hmid : (m : ℝ) / 2 < x) (hxm : x < (m : ℝ)) :
    (((m : ℝ) - x + 1)⁻¹ ^ 3 - (x + 1)⁻¹ ^ 3) +
        (((m : ℝ) - x + 1)⁻¹ ^ 2 - (x + 1)⁻¹ ^ 2) ≤
      tailH'' m x := by
  set u := (m : ℝ) - x
  set v := x
  have hu : 0 < u := by linarith
  have huv : u < v := by linarith
  have hv : 0 < v := lt_trans hu huv
  have hsum_u3 : Summable (fun j : ℕ => 2 / (u + (j : ℝ) + 1) ^ 3) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (summable_inv_add_one_cube.mul_left 2)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)) (by norm_num)
  have hsum_v3 : Summable (fun j : ℕ => 2 / (v + (j : ℝ) + 1) ^ 3) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (summable_inv_add_one_cube.mul_left 2)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)) (by norm_num)
  have hsum_diff : Summable (fun j : ℕ =>
      2 / ((m : ℝ) + (j : ℝ) + 1 - x) ^ 3 - 2 / (x + (j : ℝ) + 1) ^ 3) := by
    refine (hsum_u3.sub hsum_v3).congr fun j => ?_
    have heq : (m : ℝ) + (j : ℝ) + 1 - x = u + (j : ℝ) + 1 := by simp only [u]; ring
    rw [heq]
  have hterm_mono : ∀ a b : ℝ, 0 < a → a < b →
      ((a ^ 3)⁻¹ + ((a + 1) ^ 3)⁻¹) - ((b ^ 3)⁻¹ + ((b + 1) ^ 3)⁻¹) ≥
        ((a ^ 2)⁻¹ - ((a + 1) ^ 2)⁻¹) - ((b ^ 2)⁻¹ - ((b + 1) ^ 2)⁻¹) := by
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    have hident : ∀ t : ℝ, 0 < t →
        ((t ^ 3)⁻¹ + ((t + 1) ^ 3)⁻¹) - ((t ^ 2)⁻¹ - ((t + 1) ^ 2)⁻¹) =
          2 / (t ^ 2 * (t + 1) ^ 3) + 1 / (t ^ 3 * (t + 1) ^ 3) := by
      intro t ht
      have ht1 : t + 1 ≠ 0 := by linarith
      field_simp [ht.ne', ht1]
      ring
    have h1 : 2 / (b ^ 2 * (b + 1) ^ 3) ≤ 2 / (a ^ 2 * (a + 1) ^ 3) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by norm_num)
      exact mul_le_mul (sq_le_sq' (by linarith) hab.le)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)
    have h2 : 1 / (b ^ 3 * (b + 1) ^ 3) ≤ 1 / (a ^ 3 * (a + 1) ^ 3) := by
      rw [one_div, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact mul_le_mul (pow_le_pow_left₀ ha.le hab.le 3)
        (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)
    linarith [hident a ha, hident b hb]
  have hpartial : ∀ N : ℕ,
      (((u + 1) ^ 3)⁻¹ - ((v + 1) ^ 3)⁻¹) + (((u + 1) ^ 2)⁻¹ - ((v + 1) ^ 2)⁻¹) -
        ((((u + (N : ℝ) + 1) ^ 3)⁻¹ - ((v + (N : ℝ) + 1) ^ 3)⁻¹) +
          (((u + (N : ℝ) + 1) ^ 2)⁻¹ - ((v + (N : ℝ) + 1) ^ 2)⁻¹)) ≤
      ∑ j ∈ Finset.range N, (2 / ((m : ℝ) + (j : ℝ) + 1 - x) ^ 3 - 2 / (x + (j : ℝ) + 1) ^ 3) := by
    intro N
    have hsum_trap : ∑ j ∈ Finset.range N,
        ((((u + (j : ℝ) + 1) ^ 3)⁻¹ + ((u + ((j + 1 : ℕ) : ℝ) + 1) ^ 3)⁻¹) -
          (((v + (j : ℝ) + 1) ^ 3)⁻¹ + ((v + ((j + 1 : ℕ) : ℝ) + 1) ^ 3)⁻¹)) =
        (∑ j ∈ Finset.range N, (2 / ((m : ℝ) + (j : ℝ) + 1 - x) ^ 3 - 2 / (x + (j : ℝ) + 1) ^ 3)) -
          (((u + 1) ^ 3)⁻¹ - ((v + 1) ^ 3)⁻¹) +
          (((u + (N : ℝ) + 1) ^ 3)⁻¹ - ((v + (N : ℝ) + 1) ^ 3)⁻¹) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have heq : (m : ℝ) + (N : ℝ) + 1 - x = u + (N : ℝ) + 1 := by simp only [u]; ring
        rw [heq]
        push_cast; ring
    have hsum_tele : ∑ j ∈ Finset.range N,
        ((((u + (j : ℝ) + 1) ^ 2)⁻¹ - ((u + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) -
          (((v + (j : ℝ) + 1) ^ 2)⁻¹ - ((v + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹)) =
        (((u + 1) ^ 2)⁻¹ - ((v + 1) ^ 2)⁻¹) -
          (((u + (N : ℝ) + 1) ^ 2)⁻¹ - ((v + (N : ℝ) + 1) ^ 2)⁻¹) := by
      clear hsum_trap
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have hle : ∑ j ∈ Finset.range N,
        ((((u + (j : ℝ) + 1) ^ 2)⁻¹ - ((u + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹) -
          (((v + (j : ℝ) + 1) ^ 2)⁻¹ - ((v + ((j + 1 : ℕ) : ℝ) + 1) ^ 2)⁻¹)) ≤
      ∑ j ∈ Finset.range N,
        ((((u + (j : ℝ) + 1) ^ 3)⁻¹ + ((u + ((j + 1 : ℕ) : ℝ) + 1) ^ 3)⁻¹) -
          (((v + (j : ℝ) + 1) ^ 3)⁻¹ + ((v + ((j + 1 : ℕ) : ℝ) + 1) ^ 3)⁻¹)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hstep := hterm_mono (u + (j : ℝ) + 1) (v + (j : ℝ) + 1) (by positivity) (by linarith)
      have hu1 : u + (j : ℝ) + 1 + 1 = u + ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hv1 : v + (j : ℝ) + 1 + 1 = v + ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hu1, hv1] at hstep
      exact hstep
    rw [hsum_tele, hsum_trap] at hle
    linarith
  have hrem0 : Tendsto (fun N : ℕ =>
      (((u + (N : ℝ) + 1) ^ 3)⁻¹ - ((v + (N : ℝ) + 1) ^ 3)⁻¹) +
        (((u + (N : ℝ) + 1) ^ 2)⁻¹ - ((v + (N : ℝ) + 1) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have hpow0 : ∀ (c : ℝ) (p : ℕ), 0 < p →
        Tendsto (fun N : ℕ => ((c + (N : ℝ) + 1) ^ p)⁻¹) atTop (𝓝 0) := by
      intro c p hp
      have hlin : Tendsto (fun N : ℕ => c + (N : ℝ) + 1) atTop atTop := by
        have h1 := tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add
          (tendsto_const_nhds (x := c + 1))
        exact h1.congr fun N => by ring
      exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hp.ne').comp hlin)
    simpa using ((hpow0 u 3 (by norm_num)).sub (hpow0 v 3 (by norm_num))).add
      ((hpow0 u 2 (by norm_num)).sub (hpow0 v 2 (by norm_num)))
  have hlimL : Tendsto (fun N : ℕ =>
      (((u + 1) ^ 3)⁻¹ - ((v + 1) ^ 3)⁻¹) + (((u + 1) ^ 2)⁻¹ - ((v + 1) ^ 2)⁻¹) -
        ((((u + (N : ℝ) + 1) ^ 3)⁻¹ - ((v + (N : ℝ) + 1) ^ 3)⁻¹) +
          (((u + (N : ℝ) + 1) ^ 2)⁻¹ - ((v + (N : ℝ) + 1) ^ 2)⁻¹))) atTop
      (𝓝 ((((u + 1) ^ 3)⁻¹ - ((v + 1) ^ 3)⁻¹) + (((u + 1) ^ 2)⁻¹ - ((v + 1) ^ 2)⁻¹))) := by
    simpa using tendsto_const_nhds.sub hrem0
  have hlimR : Tendsto (fun N : ℕ =>
      ∑ j ∈ Finset.range N, (2 / ((m : ℝ) + (j : ℝ) + 1 - x) ^ 3 - 2 / (x + (j : ℝ) + 1) ^ 3))
      atTop (𝓝 (tailH'' m x)) :=
    hsum_diff.hasSum.tendsto_sum_nat
  have hle := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hpartial)
  simpa only [u, v, inv_pow] using hle

/-- Standalone Case A algebraic certificate (`1 / 3 ≤ s < 1`, `0 < X < 1`). -/
private lemma poly_caseA {X s : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hs13 : 1 / 3 ≤ s) (hs1 : s < 1) :
    4 * (3 + 2 * X) * (3 + 2 * s * X) * (3 * (1 + s) + 2 * X * (1 + s ^ 2)) ^ 4 ≤
      97 * 729 * s * ((1 + s) + X * (1 + s + s ^ 2)) ^ 2 := by
  have hs0 : 0 < s := by linarith
  set f3 := 3 * (1 + s) + 2 * X * (1 + s ^ 2)
  set g := (1 + s) + X * (1 + s + s ^ 2)
  have hf3_pos : 0 < f3 := by positivity
  have h1X : 0 ≤ 1 - X := by linarith
  have hstep1 : f3 ≤ (3 - X / 2) * g := by
    have hdiff : (3 - X / 2) * g - f3 =
        (X / 2) * ((1 - X) * (1 + s + s ^ 2) + 4 * s + s ^ 2) := by
      simp only [f3, g]; ring
    have hnn : 0 ≤ (X / 2) * ((1 - X) * (1 + s + s ^ 2) + 4 * s + s ^ 2) := by positivity
    linarith
  have hstep2 : (3 + 2 * X) * (3 - X / 2) ^ 2 ≤ 125 / 4 := by
    have hdiff : 125 / 4 - (3 + 2 * X) * (3 - X / 2) ^ 2 =
        (1 - X) ^ 2 * (17 - 2 * X) / 4 := by ring
    have h17 : 0 ≤ 17 - 2 * X := by linarith
    have hnn : 0 ≤ (1 - X) ^ 2 * (17 - 2 * X) / 4 := by positivity
    linarith
  have hstep3 : 125 * (3 + 2 * s) * (5 + 3 * s + 2 * s ^ 2) ^ 2 ≤ 97 * 729 * s := by
    set t := (3 * s - 1) / 2
    set w := 1 - t
    have ht : 0 ≤ t := by simp only [t]; linarith
    have hw : 0 ≤ w := by simp only [w, t]; linarith
    have hbern : 243 * (97 * 729 * s - 125 * (3 + 2 * s) * (5 + 3 * s + 2 * s ^ 2) ^ 2) =
        1415753 * w ^ 5 + 12962271 * t * w ^ 4 + 34074054 * t ^ 2 * w ^ 3 +
          37248066 * t ^ 3 * w ^ 2 + 16748289 * t ^ 4 * w + 1995759 * t ^ 5 := by
      simp only [w, t]; ring
    have hnn : 0 ≤ 1415753 * w ^ 5 + 12962271 * t * w ^ 4 + 34074054 * t ^ 2 * w ^ 3 +
        37248066 * t ^ 3 * w ^ 2 + 16748289 * t ^ 4 * w + 1995759 * t ^ 5 := by positivity
    linarith
  have hf3_sq : f3 ^ 2 ≤ (3 - X / 2) ^ 2 * g ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hf3_pos.le hstep1 2
  have hf3_up : f3 ≤ 5 + 3 * s + 2 * s ^ 2 := by
    simp only [f3]; nlinarith
  have h32s : 3 + 2 * s * X ≤ 3 + 2 * s := by nlinarith
  have hcomb1 : 4 * (3 + 2 * X) * (3 + 2 * s * X) * f3 ^ 4 ≤
      4 * ((3 + 2 * X) * (3 - X / 2) ^ 2) * (3 + 2 * s * X) * f3 ^ 2 * g ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hf3_sq
      (show 0 ≤ 4 * (3 + 2 * X) * (3 + 2 * s * X) * f3 ^ 2 by positivity)
    linarith
  have hcomb2 : 4 * ((3 + 2 * X) * (3 - X / 2) ^ 2) * (3 + 2 * s * X) * f3 ^ 2 * g ^ 2 ≤
      (125 * (3 + 2 * s) * (5 + 3 * s + 2 * s ^ 2) ^ 2) * g ^ 2 := by
    have hf3_sq2 : f3 ^ 2 ≤ (5 + 3 * s + 2 * s ^ 2) ^ 2 :=
      pow_le_pow_left₀ hf3_pos.le hf3_up 2
    have hm1 : 4 * ((3 + 2 * X) * (3 - X / 2) ^ 2) ≤ 125 := by linarith
    have hm2 : 4 * ((3 + 2 * X) * (3 - X / 2) ^ 2) * (3 + 2 * s * X) ≤
        125 * (3 + 2 * s) :=
      mul_le_mul hm1 h32s (by positivity) (by positivity)
    have hm3 := mul_le_mul hm2 hf3_sq2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hm3 (by positivity)
  have hcomb3 : (125 * (3 + 2 * s) * (5 + 3 * s + 2 * s ^ 2) ^ 2) * g ^ 2 ≤
      97 * 729 * s * g ^ 2 := by
    exact mul_le_mul_of_nonneg_right hstep3 (sq_nonneg g)
  exact hcomb1.trans (hcomb2.trans hcomb3)

/-- Standalone Case B algebraic certificate (`0 < s < 1 / 3`, `0 < X < 1`). -/
private lemma poly_caseB {X s : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hs0 : 0 < s) (hs13 : s < 1 / 3) :
    (3 * (1 + s) + 2 * X * (1 + s ^ 2)) ^ 2 ≤
      27 * (1 - s) * ((1 + s) + X * (1 + s + s ^ 2)) := by
  have h0 : 0 ≤ 27 * (1 - s) * (1 + s) - (3 * (1 + s)) ^ 2 := by nlinarith
  have h1 : 0 ≤ 27 * (1 - s) * (2 + 2 * s + s ^ 2) - (5 + 3 * s + 2 * s ^ 2) ^ 2 := by
    have hs2 : s ^ 2 ≤ 1 / 9 := by nlinarith
    have hs3 : s ^ 3 ≤ 1 / 27 := by nlinarith
    have hs4 : s ^ 4 ≤ 1 / 81 := by nlinarith
    nlinarith
  have hconv : 27 * (1 - s) * ((1 + s) + X * (1 + s + s ^ 2)) -
        (3 * (1 + s) + 2 * X * (1 + s ^ 2)) ^ 2 =
      (1 - X) * (27 * (1 - s) * (1 + s) - (3 * (1 + s)) ^ 2) +
        X * (27 * (1 - s) * (2 + 2 * s + s ^ 2) - (5 + 3 * s + 2 * s ^ 2) ^ 2) +
        4 * X * (1 - X) * (1 + s ^ 2) ^ 2 := by ring
  have h1X : 0 ≤ 1 - X := by linarith
  nlinarith [mul_nonneg h1X h0, mul_nonneg hX0.le h1,
    mul_nonneg (mul_nonneg hX0.le h1X) (sq_nonneg (1 + s ^ 2))]

/-- Unscaled Case A certificate avoiding high-degree polynomial expansion. -/
private lemma poly_caseA_unscaled {X Y : ℝ} (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hYX : Y < X) (hs13 : 1 / 3 ≤ Y / X) :
    4 * ((X - Y) ^ 2 * (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) / (X * Y)) *
      (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 4 ≤
      97 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y)) ^ 2 := by
  set s := Y / X
  have hs0 : 0 < s := div_pos hY0 hX0
  have hs1 : s < 1 := (div_lt_one hX0).mpr hYX
  have hY_eq : Y = s * X := (div_mul_cancel₀ Y hX0.ne').symm
  have hpoly := poly_caseA hX0 hX1 hs13 hs1
  set f3 := 3 * (1 + s) + 2 * X * (1 + s ^ 2)
  set g := (1 + s) + X * (1 + s + s ^ 2)
  have hf_eq : X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2 = (X / 3) * f3 := by
    rw [hY_eq]; simp only [f3]; ring
  have hg_eq : X ^ 2 + X * Y + Y ^ 2 + X + Y = X * g := by
    rw [hY_eq]; simp only [g]; ring
  have hp_eq : (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) =
      (1 / 9) * (3 + 2 * X) * (3 + 2 * s * X) := by
    rw [hY_eq]; ring
  have hL : 4 * ((X - Y) ^ 2 * (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) / (X * Y)) *
        (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 4 =
      ((X - Y) ^ 2 * X ^ 2 / (729 * s)) *
        (4 * (3 + 2 * X) * (3 + 2 * s * X) * f3 ^ 4) := by
    rw [hf_eq, mul_pow]
    have hnum : (X - Y) ^ 2 * (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) =
        (X - Y) ^ 2 * ((1 / 9) * (3 + 2 * X) * (3 + 2 * s * X)) := by
      rw [mul_assoc, hp_eq]
    rw [hnum, hY_eq]
    field_simp [hX0.ne', hs0.ne']
    ring
  have hR : 97 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y)) ^ 2 =
      ((X - Y) ^ 2 * X ^ 2 / (729 * s)) * (97 * 729 * s * g ^ 2) := by
    rw [hg_eq, mul_pow, mul_pow]
    field_simp [hs0.ne']
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Unscaled Case B certificate. -/
private lemma poly_caseB_unscaled {X Y : ℝ} (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hs13 : Y / X < 1 / 3) :
    (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 2 ≤
      3 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y)) := by
  set s := Y / X
  have hs0 : 0 < s := div_pos hY0 hX0
  have hY_eq : Y = s * X := (div_mul_cancel₀ Y hX0.ne').symm
  have hpolyB := poly_caseB hX0 hX1 hs0 hs13
  have hL : (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 2 =
      (X ^ 2 / 9) * (3 * (1 + s) + 2 * X * (1 + s ^ 2)) ^ 2 := by
    rw [hY_eq]; ring
  have hR : 3 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y)) =
      (X ^ 2 / 9) * (27 * (1 - s) * ((1 + s) + X * (1 + s + s ^ 2))) := by
    rw [hY_eq]; ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left hpolyB (by positivity)

/-- The core convexity inequality: for `m / 2 < x < m`,
`2 * H_m(x) * H_m'(x)^2 ≤ (π^2 + H_m(x)^2) * H_m''(x)`. -/
private lemma two_mul_tailH_mul_sq_le {m : ℕ} {x : ℝ} (hmid : (m : ℝ) / 2 < x) (hxm : x < (m : ℝ)) :
    2 * tailH m x * tailH' m x ^ 2 ≤ (Real.pi ^ 2 + tailH m x ^ 2) * tailH'' m x := by
  set u := (m : ℝ) - x
  set v := x
  have hu : 0 < u := by linarith
  have huv : u < v := by linarith
  have hv : 0 < v := lt_trans hu huv
  set X := (u + 1)⁻¹
  set Y := (v + 1)⁻¹
  have hX0 : 0 < X := by positivity
  have hY0 : 0 < Y := by positivity
  have hX1 : X < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hYX : Y < X := inv_strictAnti₀ (by linarith) (by linarith)
  have hH_nn : 0 ≤ tailH m x := by
    refine tsum_nonneg fun j => sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))
  have hH'_nn : 0 ≤ tailH' m x := tsum_nonneg fun j => by positivity
  have hH''_lb : (X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y) ≤ tailH'' m x := by
    have h1 := tailH''_ge_poly hmid hxm
    have h2 : (X ^ 3 - Y ^ 3) + (X ^ 2 - Y ^ 2) =
        (X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y) := by ring
    simpa only [u, v, X, Y, h2] using h1
  have hH''_pos : 0 < tailH'' m x := lt_of_lt_of_le (by positivity) hH''_lb
  have hS2u : ∑' j : ℕ, ((u + (j : ℝ) + 1) ^ 2)⁻¹ ≤ X + (2 / 3) * X ^ 2 :=
    tsum_inv_sq_le_poly hu
  have hS2v : ∑' j : ℕ, ((v + (j : ℝ) + 1) ^ 2)⁻¹ ≤ Y + (2 / 3) * Y ^ 2 :=
    tsum_inv_sq_le_poly hv
  have hS2u_nn : 0 ≤ ∑' j : ℕ, ((u + (j : ℝ) + 1) ^ 2)⁻¹ := tsum_nonneg fun _ => by positivity
  have hS2v_nn : 0 ≤ ∑' j : ℕ, ((v + (j : ℝ) + 1) ^ 2)⁻¹ := tsum_nonneg fun _ => by positivity
  have hH'_eq : tailH' m x =
      (∑' j : ℕ, ((u + (j : ℝ) + 1) ^ 2)⁻¹) + (∑' j : ℕ, ((v + (j : ℝ) + 1) ^ 2)⁻¹) := by
    unfold tailH'
    have hcongr : (fun j : ℕ => (((m : ℝ) + (j : ℝ) + 1 - x) ^ 2)⁻¹) =
        fun j : ℕ => ((u + (j : ℝ) + 1) ^ 2)⁻¹ := by
      funext j; simp only [u]; ring_nf
    rw [Summable.tsum_add (by rw [hcongr]; exact summable_inv_sq_shift hu)
      (summable_inv_sq_shift hv), hcongr]
  have hH'_ub : tailH' m x ≤ X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2 := by
    linarith [hH'_eq, hS2u, hS2v]
  have hH_sq_ub : tailH m x ^ 2 ≤
      (X - Y) ^ 2 * (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) / (X * Y) := by
    have hvu : v - u = (X - Y) / (X * Y) := by
      have hu1 : u + 1 = X⁻¹ := (inv_inv (u + 1)).symm
      have hv1 : v + 1 = Y⁻¹ := (inv_inv (v + 1)).symm
      have hsub : v - u = Y⁻¹ - X⁻¹ := by linarith
      rw [hsub]
      field_simp [hX0.ne', hY0.ne']
    have hH_eq : tailH m x =
        (v - u) * ∑' j : ℕ, (u + (j : ℝ) + 1)⁻¹ * (v + (j : ℝ) + 1)⁻¹ := by
      rw [← tsum_mul_left]
      unfold tailH
      refine tsum_congr fun j => ?_
      change ((m : ℝ) + (j : ℝ) + 1 - x)⁻¹ - (v + (j : ℝ) + 1)⁻¹ =
        (v - u) * ((u + (j : ℝ) + 1)⁻¹ * (v + (j : ℝ) + 1)⁻¹)
      have h1 : (m : ℝ) + (j : ℝ) + 1 - x = u + (j : ℝ) + 1 := by simp only [u]; ring
      rw [h1]
      have hp1 : 0 < u + (j : ℝ) + 1 := by positivity
      have hp2 : 0 < v + (j : ℝ) + 1 := by positivity
      field_simp [hp1.ne', hp2.ne']
      ring
    have hsum_fg : Summable (fun j : ℕ => (u + (j : ℝ) + 1)⁻¹ * (v + (j : ℝ) + 1)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
        (summable_inv_sq_shift hu)
      rw [sq, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)
    have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq
      (f := fun j : ℕ => (u + (j : ℝ) + 1)⁻¹) (g := fun j : ℕ => (v + (j : ℝ) + 1)⁻¹)
      (by simpa only [inv_pow] using summable_inv_sq_shift hu)
      (by simpa only [inv_pow] using summable_inv_sq_shift hv) hsum_fg
    simp only [inv_pow] at hcs
    have hprod_le : (∑' j : ℕ, ((u + (j : ℝ) + 1) ^ 2)⁻¹) *
        (∑' j : ℕ, ((v + (j : ℝ) + 1) ^ 2)⁻¹) ≤
        (X + (2 / 3) * X ^ 2) * (Y + (2 / 3) * Y ^ 2) :=
      mul_le_mul hS2u hS2v hS2v_nn (by positivity)
    rw [hH_eq, mul_pow]
    calc (v - u) ^ 2 * (∑' j : ℕ, (u + (j : ℝ) + 1)⁻¹ * (v + (j : ℝ) + 1)⁻¹) ^ 2
        ≤ (v - u) ^ 2 * ((X + (2 / 3) * X ^ 2) * (Y + (2 / 3) * Y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs.trans hprod_le) (sq_nonneg _)
      _ = (X - Y) ^ 2 * (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) / (X * Y) := by
          rw [hvu]; field_simp [hX0.ne', hY0.ne']
  have hpi314 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi3 : (3 : ℝ) < Real.pi := by linarith
  by_cases hs_split : (1 / 3 : ℝ) ≤ Y / X
  · suffices hA : 2 * tailH m x * tailH' m x ^ 2 ≤ Real.pi ^ 2 * tailH'' m x by
      nlinarith [sq_nonneg (tailH m x)]
    have hpi2 : (9.85 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hpi4 : (97 : ℝ) ≤ Real.pi ^ 4 := by
      calc (97 : ℝ) ≤ (9.85 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.pi ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hpi2 2
        _ = Real.pi ^ 4 := by ring
    have hsq_goal : (2 * tailH m x * tailH' m x ^ 2) ^ 2 ≤ (Real.pi ^ 2 * tailH'' m x) ^ 2 := by
      have hLHS_le : (2 * tailH m x * tailH' m x ^ 2) ^ 2 ≤
          4 * ((X - Y) ^ 2 * (1 + (2 / 3) * X) * (1 + (2 / 3) * Y) / (X * Y)) *
            (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 4 := by
        have h1 : (2 * tailH m x * tailH' m x ^ 2) ^ 2 =
            4 * tailH m x ^ 2 * tailH' m x ^ 4 := by ring
        rw [h1]
        have h4 : tailH' m x ^ 4 ≤ (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 4 :=
          pow_le_pow_left₀ hH'_nn hH'_ub 4
        have hmul := mul_le_mul hH_sq_ub h4 (by positivity) (by positivity)
        linarith
      have hRHS_ge : 97 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y)) ^ 2 ≤
          (Real.pi ^ 2 * tailH'' m x) ^ 2 := by
        have h1 : (Real.pi ^ 2 * tailH'' m x) ^ 2 = Real.pi ^ 4 * tailH'' m x ^ 2 := by ring
        rw [h1]
        have h2 : ((X - Y) * (X ^ 2 + X * Y + Y ^ 2 + X + Y)) ^ 2 ≤ tailH'' m x ^ 2 :=
          pow_le_pow_left₀ (by positivity) hH''_lb 2
        exact mul_le_mul hpi4 h2 (by positivity) (by positivity)
      exact hLHS_le.trans ((poly_caseA_unscaled hX0 hX1 hY0 hYX hs_split).trans hRHS_ge)
    have hb_pos : 0 < Real.pi ^ 2 * tailH'' m x := by positivity
    by_contra hlt
    push Not at hlt
    have hsq_gt : (Real.pi ^ 2 * tailH'' m x) ^ 2 < (2 * tailH m x * tailH' m x ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hlt hb_pos.le (by norm_num)
    linarith
  · push Not at hs_split
    have hB : tailH' m x ^ 2 ≤ 3 * tailH'' m x := by
      have hsq : tailH' m x ^ 2 ≤ (X + (2 / 3) * X ^ 2 + Y + (2 / 3) * Y ^ 2) ^ 2 :=
        pow_le_pow_left₀ hH'_nn hH'_ub 2
      exact hsq.trans ((poly_caseB_unscaled hX0 hX1 hY0 hs_split).trans
        (mul_le_mul_of_nonneg_left hH''_lb (by norm_num)))
    have hBpi : tailH' m x ^ 2 ≤ Real.pi * tailH'' m x := by nlinarith
    have hamgm : 2 * tailH m x * Real.pi ≤ Real.pi ^ 2 + tailH m x ^ 2 := by
      nlinarith [sq_nonneg (Real.pi - tailH m x)]
    calc 2 * tailH m x * tailH' m x ^ 2
        ≤ 2 * tailH m x * (Real.pi * tailH'' m x) :=
          mul_le_mul_of_nonneg_left hBpi (by linarith)
      _ = (2 * tailH m x * Real.pi) * tailH'' m x := by ring
      _ ≤ (Real.pi ^ 2 + tailH m x ^ 2) * tailH'' m x :=
          mul_le_mul_of_nonneg_right hamgm hH''_pos.le

end TelescopingBounds

section InverseIndexMap

/-- The smooth inverse-index function `K_m(x) = x - 1/2 - (1/π) arctan(H_m(x) / π)` on `(0, m)`,
which satisfies `K_m(r_k) = k` at every critical point `r_k` of `stdPoly m`. -/
private noncomputable def mapK (m : ℕ) (x : ℝ) : ℝ :=
  x - 1 / 2 - Real.pi⁻¹ * Real.arctan (tailH m x / Real.pi)

/-- The explicit derivative `K_m'(x) = 1 - H_m'(x) / (π^2 + H_m(x)^2)`. -/
private noncomputable def mapK' (m : ℕ) (x : ℝ) : ℝ :=
  1 - tailH' m x / (Real.pi ^ 2 + tailH m x ^ 2)

private lemma hasDerivAt_mapK {m : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (m : ℝ)) :
    HasDerivAt (mapK m) (mapK' m x) x := by
  have hH := hasDerivAt_tailH hx
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiv : HasDerivAt (fun z => tailH m z / Real.pi) (tailH' m x / Real.pi) x :=
    hH.div_const Real.pi
  have hatan : HasDerivAt (fun z => Real.arctan (tailH m z / Real.pi))
      ((1 / (1 + (tailH m x / Real.pi) ^ 2)) * (tailH' m x / Real.pi)) x := by
    change HasDerivAt (Real.arctan ∘ fun z => tailH m z / Real.pi) _ x
    exact (Real.hasDerivAt_arctan (tailH m x / Real.pi)).comp x hdiv
  have hscaled : HasDerivAt (fun z => Real.pi⁻¹ * Real.arctan (tailH m z / Real.pi))
      (Real.pi⁻¹ * ((1 / (1 + (tailH m x / Real.pi) ^ 2)) * (tailH' m x / Real.pi))) x :=
    hatan.const_mul Real.pi⁻¹
  have hlin : HasDerivAt (fun z : ℝ => z - 1 / 2) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
  have hsub := hlin.fun_sub hscaled
  have hval : 1 - Real.pi⁻¹ * ((1 / (1 + (tailH m x / Real.pi) ^ 2)) * (tailH' m x / Real.pi)) =
      mapK' m x := by
    unfold mapK'
    have hden : Real.pi ^ 2 + tailH m x ^ 2 ≠ 0 := by positivity
    have hden2 : 1 + (tailH m x / Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hden, hden2]
  change HasDerivAt (fun z => z - 1 / 2 - Real.pi⁻¹ * Real.arctan (tailH m z / Real.pi))
    (mapK' m x) x
  rw [← hval]
  exact hsub

private lemma hasDerivAt_mapK' {m : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (m : ℝ)) :
    HasDerivAt (mapK' m)
      (-((tailH'' m x * (Real.pi ^ 2 + tailH m x ^ 2) - 2 * tailH m x * tailH' m x ^ 2) /
        (Real.pi ^ 2 + tailH m x ^ 2) ^ 2)) x := by
  have hH := hasDerivAt_tailH hx
  have hH' := hasDerivAt_tailH' hx
  have hden : Real.pi ^ 2 + tailH m x ^ 2 ≠ 0 := by positivity
  have hdenom : HasDerivAt (fun z => Real.pi ^ 2 + tailH m z ^ 2)
      (2 * tailH m x * tailH' m x) x := by
    have hsq : HasDerivAt (fun z => tailH m z ^ 2) (2 * tailH m x * tailH' m x) x := by
      simpa [mul_comm, mul_assoc] using hH.fun_pow 2
    simpa using hsq.const_add (Real.pi ^ 2)
  have hquot := hH'.fun_div hdenom hden
  have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub hquot
  have hval : 0 - (tailH'' m x * (Real.pi ^ 2 + tailH m x ^ 2) -
        tailH' m x * (2 * tailH m x * tailH' m x)) / (Real.pi ^ 2 + tailH m x ^ 2) ^ 2 =
      -((tailH'' m x * (Real.pi ^ 2 + tailH m x ^ 2) - 2 * tailH m x * tailH' m x ^ 2) /
        (Real.pi ^ 2 + tailH m x ^ 2) ^ 2) := by ring
  change HasDerivAt (fun z => 1 - tailH' m z / (Real.pi ^ 2 + tailH m z ^ 2)) _ x
  rw [← hval]
  exact hsub

private lemma mapK'_pos {m : ℕ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (m : ℝ)) : 0 < mapK' m x := by
  unfold mapK'
  have hu : 0 < (m : ℝ) - x := by linarith [hx.2]
  have hv : 0 < x := hx.1
  have hS2u := tsum_inv_sq_le_peeled hu
  have hS2v := tsum_inv_sq_le_peeled hv
  have hbu : (((m : ℝ) - x + 1) ^ 2)⁻¹ + ((m : ℝ) - x + 3 / 2)⁻¹ ≤ 5 / 3 := by
    have h1 : (((m : ℝ) - x + 1) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith)
    have h2 : ((m : ℝ) - x + 3 / 2)⁻¹ ≤ 2 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hbv : ((x + 1) ^ 2)⁻¹ + (x + 3 / 2)⁻¹ ≤ 5 / 3 := by
    have h1 : ((x + 1) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h2 : (x + 3 / 2)⁻¹ ≤ 2 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hH'_eq : tailH' m x =
      (∑' j : ℕ, (((m : ℝ) - x + (j : ℝ) + 1) ^ 2)⁻¹) +
        (∑' j : ℕ, ((x + (j : ℝ) + 1) ^ 2)⁻¹) := by
    unfold tailH'
    have hcongr : (fun j : ℕ => (((m : ℝ) + (j : ℝ) + 1 - x) ^ 2)⁻¹) =
        fun j : ℕ => (((m : ℝ) - x + (j : ℝ) + 1) ^ 2)⁻¹ := by
      funext j; ring_nf
    rw [Summable.tsum_add (by rw [hcongr]; exact summable_inv_sq_shift hu)
      (summable_inv_sq_shift hv), hcongr]
  have hH'_le : tailH' m x ≤ 10 / 3 := by linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden : (9 : ℝ) < Real.pi ^ 2 + tailH m x ^ 2 := by nlinarith [sq_nonneg (tailH m x)]
  have hlt : tailH' m x / (Real.pi ^ 2 + tailH m x ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

private lemma mapK'_antitoneOn_right (m : ℕ) (hm : 1 ≤ m) :
    AntitoneOn (mapK' m) (Ico ((m : ℝ) / 2) (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : Ico ((m : ℝ) / 2) (m : ℝ) ⊆ Ioo (0 : ℝ) (m : ℝ) := fun y hy =>
    ⟨by linarith [hy.1], hy.2⟩
  refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) ?_ ?_ ?_
  · exact fun y hy => (hasDerivAt_mapK' (hsub hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ico] at hy
    exact (hasDerivAt_mapK' ⟨by linarith [hy.1], hy.2⟩).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ico] at hy
    rw [(hasDerivAt_mapK' ⟨by linarith [hy.1], hy.2⟩).deriv]
    have hnum := two_mul_tailH_mul_sq_le hy.1 hy.2
    have hden : 0 < (Real.pi ^ 2 + tailH m y ^ 2) ^ 2 := by positivity
    have hdiv : 0 ≤ (tailH'' m y * (Real.pi ^ 2 + tailH m y ^ 2) - 2 * tailH m y * tailH' m y ^ 2) /
        (Real.pi ^ 2 + tailH m y ^ 2) ^ 2 :=
      div_nonneg (by linarith) hden.le
    linarith

private lemma mapK_midpoint (m : ℕ) : mapK m ((m : ℝ) / 2) = ((m : ℝ) - 1) / 2 := by
  unfold mapK
  rw [tailH_midpoint, zero_div, Real.arctan_zero, mul_zero, sub_zero]
  ring

private lemma mapK_critPt {m k : ℕ} (hk : k < m) : mapK m (critPt m k) = (k : ℝ) := by
  have hmem := critPt_mem_Ioo hk
  have hroot := critPt_isRoot hk
  have hlog := isRoot_imp_logDerivSum_eq_zero hroot
  have hx0 : 0 < critPt m k := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hmem.1]
  have hxm : critPt m k < (m : ℝ) := by
    have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
    linarith [hmem.2]
  have hnotInt : ∀ n : ℤ, critPt m k ≠ (n : ℝ) := by
    intro n heq
    have h1 : (k : ℤ) < n := by exact_mod_cast (heq ▸ hmem.1 : (k : ℝ) < (n : ℝ))
    have h2 : n < (k : ℤ) + 1 := by exact_mod_cast (heq ▸ hmem.2 : (n : ℝ) < (k : ℝ) + 1)
    omega
  have hcot := logDerivSum_eq_cot_add_tailH hx0 hxm hnotInt
  rw [hlog] at hcot
  set θ := critPt m k - (k : ℝ)
  have hθ0 : 0 < θ := by simp only [θ]; linarith [hmem.1]
  have hθ1 : θ < 1 := by simp only [θ]; linarith [hmem.2]
  have htan : Real.tan (Real.pi * (θ - 1 / 2)) = tailH m (critPt m k) / Real.pi := by
    have harg : Real.pi * (θ - 1 / 2) = Real.pi * θ - Real.pi / 2 := by ring
    rw [harg, Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    have hshift : Real.pi * critPt m k = Real.pi * θ + (k : ℕ) * Real.pi := by
      simp only [θ]; ring
    have hsin : Real.sin (Real.pi * critPt m k) = (-1 : ℝ) ^ k * Real.sin (Real.pi * θ) := by
      rw [hshift, Real.sin_add_nat_mul_pi]
    have hcos : Real.cos (Real.pi * critPt m k) = (-1 : ℝ) ^ k * Real.cos (Real.pi * θ) := by
      rw [hshift, Real.cos_add_nat_mul_pi]
    have hsinθ_ne : Real.sin (Real.pi * θ) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ0)
        (by nlinarith [Real.pi_pos])).ne'
    have hrat : Real.cos (Real.pi * critPt m k) / Real.sin (Real.pi * critPt m k) =
        Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) := by
      rw [hcos, hsin]
      have hne : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [hne, hsinθ_ne]
    rw [hrat] at hcot
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [eq_div_iff hpi]
    have halg : -Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) * Real.pi =
        -(Real.pi * (Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ))) := by ring
    linarith
  have hlt1 : -(Real.pi / 2) < Real.pi * (θ - 1 / 2) := by nlinarith [Real.pi_pos]
  have hlt2 : Real.pi * (θ - 1 / 2) < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hatan : Real.arctan (tailH m (critPt m k) / Real.pi) = Real.pi * (θ - 1 / 2) := by
    rw [← htan, Real.arctan_tan hlt1 hlt2]
  unfold mapK
  rw [hatan]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [θ]
  field_simp [hpi]
  ring

private lemma critPt_gap_le_right {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k + 1 < m)
    (hright : (m : ℝ) / 2 ≤ (critPt m (k - 1) + critPt m k) / 2) :
    critPt m k - critPt m (k - 1) ≤ critPt m (k + 1) - critPt m k := by
  have hk_lt : k < m := by omega
  have hkm1_lt : k - 1 < m := by omega
  have hanti := mapK'_antitoneOn_right m (by omega)
  have hr1_lt_r2 : critPt m (k - 1) < critPt m k := critPt_strictMono hkm1_lt hk_lt (by omega)
  have hr2_lt_r3 : critPt m k < critPt m (k + 1) := critPt_strictMono hk_lt hkm (by omega)
  have hr3_lt_m : critPt m (k + 1) < (m : ℝ) := by
    have h := (critPt_mem_Ioo hkm).2
    have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ m)
    linarith
  have hmvt_right : ∃ ξ₂ ∈ Ioo (critPt m k) (critPt m (k + 1)),
      mapK' m ξ₂ = 1 / (critPt m (k + 1) - critPt m k) := by
    have hcont : ContinuousOn (mapK m) (Icc (critPt m k) (critPt m (k + 1))) := by
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le
        (lt_of_le_of_lt (Nat.cast_nonneg k) (critPt_mem_Ioo hk_lt).1) hz.1
      have hzm : z < (m : ℝ) := lt_of_le_of_lt hz.2 hr3_lt_m
      exact (hasDerivAt_mapK ⟨hz0, hzm⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Ioo (critPt m k) (critPt m (k + 1)), HasDerivAt (mapK m) (mapK' m z) z := by
      intro z hz
      have hz0 : 0 < z :=
        lt_trans (lt_of_le_of_lt (Nat.cast_nonneg k) (critPt_mem_Ioo hk_lt).1) hz.1
      exact hasDerivAt_mapK ⟨hz0, lt_trans hz.2 hr3_lt_m⟩
    obtain ⟨ξ₂, hξ₂, heq⟩ := exists_hasDerivAt_eq_slope (mapK m) (mapK' m) hr2_lt_r3 hcont hdiff
    rw [mapK_critPt hkm, mapK_critPt hk_lt] at heq
    refine ⟨ξ₂, hξ₂, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using heq
  obtain ⟨ξ₂, hξ₂, hK'₂⟩ := hmvt_right
  have hK'₂_pos : 0 < mapK' m ξ₂ := by
    rw [hK'₂]; exact one_div_pos.mpr (by linarith)
  by_cases hleft : (m : ℝ) / 2 ≤ critPt m (k - 1)
  · have hmvt_left : ∃ ξ₁ ∈ Ioo (critPt m (k - 1)) (critPt m k),
        mapK' m ξ₁ = 1 / (critPt m k - critPt m (k - 1)) := by
      have hcont : ContinuousOn (mapK m) (Icc (critPt m (k - 1)) (critPt m k)) := by
        intro z hz
        have hz0 : 0 < z := lt_of_lt_of_le
          (lt_of_le_of_lt (Nat.cast_nonneg (k - 1)) (critPt_mem_Ioo hkm1_lt).1) hz.1
        have hzm : z < (m : ℝ) := lt_of_le_of_lt hz.2 (lt_trans hr2_lt_r3 hr3_lt_m)
        exact (hasDerivAt_mapK ⟨hz0, hzm⟩).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo (critPt m (k - 1)) (critPt m k),
          HasDerivAt (mapK m) (mapK' m z) z := by
        intro z hz
        have hz0 : 0 < z := lt_trans
          (lt_of_le_of_lt (Nat.cast_nonneg (k - 1)) (critPt_mem_Ioo hkm1_lt).1) hz.1
        exact hasDerivAt_mapK ⟨hz0, lt_trans hz.2 (lt_trans hr2_lt_r3 hr3_lt_m)⟩
      obtain ⟨ξ₁, hξ₁, heq⟩ := exists_hasDerivAt_eq_slope (mapK m) (mapK' m) hr1_lt_r2 hcont hdiff
      rw [mapK_critPt hk_lt, mapK_critPt hkm1_lt] at heq
      have hdiff_k : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; ring
      rw [hdiff_k] at heq
      exact ⟨ξ₁, hξ₁, heq⟩
    obtain ⟨ξ₁, hξ₁, hK'₁⟩ := hmvt_left
    have hξ₁_mem : ξ₁ ∈ Ico ((m : ℝ) / 2) (m : ℝ) :=
      ⟨le_trans hleft hξ₁.1.le, lt_trans hξ₁.2 (lt_trans hr2_lt_r3 hr3_lt_m)⟩
    have hξ₂_mem : ξ₂ ∈ Ico ((m : ℝ) / 2) (m : ℝ) :=
      ⟨le_trans hleft (le_trans hr1_lt_r2.le hξ₂.1.le), lt_trans hξ₂.2 hr3_lt_m⟩
    have hle : mapK' m ξ₂ ≤ mapK' m ξ₁ := hanti hξ₁_mem hξ₂_mem (le_trans hξ₁.2.le hξ₂.1.le)
    rw [hK'₁, hK'₂, one_div_le_one_div (by linarith) (by linarith)] at hle
    exact hle
  · push Not at hleft
    have hm_eq : m = 2 * k := by
      have hgt_mid : (m : ℝ) / 2 < critPt m k := by linarith
      have hmid_le : m - 1 - k < k := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hsym := critPt_reflect hk_lt
          rw [← heq] at hsym
          linarith
        · have hsym := critPt_reflect hk_lt
          have hgt := critPt_strictMono hk_lt (by omega : m - 1 - k < m) hlt
          linarith
      have hmid_ge : k - 1 ≤ m - 1 - k := by
        by_contra hlt
        push Not at hlt
        have hle' : m - 1 - (k - 1) ≤ k - 1 := by omega
        have hsym := critPt_reflect hkm1_lt
        rcases eq_or_lt_of_le hle' with heq | hlt'
        · rw [heq] at hsym
          linarith
        · have hlt'' := critPt_strictMono (by omega : m - 1 - (k - 1) < m) hkm1_lt hlt'
          linarith
      omega
    have hsym : critPt m (k - 1) = (m : ℝ) - critPt m k := by
      have hidx : m - 1 - k = k - 1 := by omega
      simpa only [hidx] using critPt_reflect hk_lt
    have hmR : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hm_eq
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by linarith
    have hmid_lt_rk : (m : ℝ) / 2 < critPt m k := by linarith
    have hcont : ContinuousOn (mapK m) (Icc ((m : ℝ) / 2) (critPt m k)) := by
      intro z hz
      have hz0 : 0 < z := lt_of_lt_of_le hm_pos hz.1
      have hzm : z < (m : ℝ) := lt_of_le_of_lt hz.2 (lt_trans hr2_lt_r3 hr3_lt_m)
      exact (hasDerivAt_mapK ⟨hz0, hzm⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ z ∈ Ioo ((m : ℝ) / 2) (critPt m k), HasDerivAt (mapK m) (mapK' m z) z := by
      intro z hz
      exact hasDerivAt_mapK ⟨lt_trans hm_pos hz.1,
        lt_trans hz.2 (lt_trans hr2_lt_r3 hr3_lt_m)⟩
    obtain ⟨ξ₁, hξ₁, hK'₁⟩ :=
      exists_hasDerivAt_eq_slope (mapK m) (mapK' m) hmid_lt_rk hcont hdiff
    rw [mapK_critPt hk_lt, mapK_midpoint] at hK'₁
    have hslope : ((k : ℝ) - ((m : ℝ) - 1) / 2) / (critPt m k - (m : ℝ) / 2) =
        1 / (critPt m k - critPt m (k - 1)) := by
      rw [hsym, hmR]
      have hne1 : critPt m k - 2 * (k : ℝ) / 2 ≠ 0 := by linarith
      have hne2 : critPt m k - (2 * (k : ℝ) - critPt m k) ≠ 0 := by linarith
      rw [div_eq_div_iff hne1 hne2]
      ring
    rw [hslope] at hK'₁
    have hξ₁_mem : ξ₁ ∈ Ico ((m : ℝ) / 2) (m : ℝ) :=
      ⟨hξ₁.1.le, lt_trans hξ₁.2 (lt_trans hr2_lt_r3 hr3_lt_m)⟩
    have hξ₂_mem : ξ₂ ∈ Ico ((m : ℝ) / 2) (m : ℝ) :=
      ⟨le_trans hmid_lt_rk.le hξ₂.1.le, lt_trans hξ₂.2 hr3_lt_m⟩
    have hle : mapK' m ξ₂ ≤ mapK' m ξ₁ := hanti hξ₁_mem hξ₂_mem (le_trans hξ₁.2.le hξ₂.1.le)
    rw [hK'₁, hK'₂, one_div_le_one_div (by linarith) (by linarith)] at hle
    exact hle

private lemma stdPoly_gaps_increase_right (m : ℕ) (x y z : ℝ) (hxy : x < y) (hyz : y < z)
    (hx : (stdPoly m).derivative.IsRoot x) (hy : (stdPoly m).derivative.IsRoot y)
    (hz : (stdPoly m).derivative.IsRoot z)
    (hconsec : ∀ w, (stdPoly m).derivative.IsRoot w → w ≤ x ∨ w = y ∨ z ≤ w)
    (hright : (m : ℝ) / 2 ≤ (x + y) / 2) : y - x ≤ z - y := by
  obtain ⟨a, ha, rfl⟩ := exists_index_of_isRoot hx
  obtain ⟨b, hb, rfl⟩ := exists_index_of_isRoot hy
  obtain ⟨c, hc, rfl⟩ := exists_index_of_isRoot hz
  have hab : a < b := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact lt_irrefl _ hxy
    · exact absurd hxy (not_lt.mpr (critPt_strictMono hb ha hlt).le)
  have hbc : b < c := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact lt_irrefl _ hyz
    · exact absurd hyz (not_lt.mpr (critPt_strictMono hc hb hlt).le)
  have ha_eq : a = b - 1 := by
    by_contra hne
    have hlt : a + 1 < b := by omega
    have hmid_lt : a + 1 < m := by omega
    have hw := hconsec (critPt m (a + 1)) (critPt_isRoot hmid_lt)
    have h1 := critPt_strictMono ha hmid_lt (Nat.lt_succ_self a)
    have h2 := critPt_strictMono hmid_lt hb hlt
    rcases hw with hle | heq | hge
    · linarith
    · linarith
    · linarith
  have hc_eq : c = b + 1 := by
    by_contra hne
    have hlt : b + 1 < c := by omega
    have hmid_lt : b + 1 < m := by omega
    have hw := hconsec (critPt m (b + 1)) (critPt_isRoot hmid_lt)
    have h1 := critPt_strictMono hb hmid_lt (Nat.lt_succ_self b)
    have h2 := critPt_strictMono hmid_lt hc hlt
    rcases hw with hle | heq | hge
    · linarith
    · linarith
    · linarith
  subst ha_eq hc_eq
  exact critPt_gap_le_right (by omega) hc hright

/-- **Erdős Problem 1114 (Bálint 1960):** for any real `a`, `d > 0`, and `m : ℕ`, let
`f(x) = ∏_{i=0}^m (x - (a + i d))`. Then the gaps between consecutive zeros of `f'` do not decrease
from the midpoint `a + m d / 2` outward toward either endpoint. -/
public theorem criticalGapsIncreaseOutward :
    ∀ (a d : ℝ) (m : ℕ), 0 < d → ∀ x y z : ℝ, x < y → y < z →
      (∏ i ∈ Finset.range (m + 1),
          (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))).derivative.IsRoot x →
      (∏ i ∈ Finset.range (m + 1),
          (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))).derivative.IsRoot y →
      (∏ i ∈ Finset.range (m + 1),
          (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))).derivative.IsRoot z →
      (∀ w, (∏ i ∈ Finset.range (m + 1),
          (Polynomial.X - Polynomial.C (a + (i : ℝ) * d))).derivative.IsRoot w →
        w ≤ x ∨ w = y ∨ z ≤ w) →
      (a + (m : ℝ) * d / 2 ≤ (x + y) / 2 → y - x ≤ z - y) ∧
        ((y + z) / 2 ≤ a + (m : ℝ) * d / 2 → z - y ≤ y - x) := by
  intro a d m hd x y z hxy hyz hx hy hz hconsec
  set u := (x - a) / d
  set v := (y - a) / d
  set w := (z - a) / d
  have hx_eq : a + d * u = x := by simp only [u]; field_simp [hd.ne']; ring
  have hy_eq : a + d * v = y := by simp only [v]; field_simp [hd.ne']; ring
  have hz_eq : a + d * w = z := by simp only [w]; field_simp [hd.ne']; ring
  have hu : (stdPoly m).derivative.IsRoot u :=
    (apPoly_deriv_isRoot_iff a d hd m u).mp (hx_eq.symm ▸ hx)
  have hv : (stdPoly m).derivative.IsRoot v :=
    (apPoly_deriv_isRoot_iff a d hd m v).mp (hy_eq.symm ▸ hy)
  have hw : (stdPoly m).derivative.IsRoot w :=
    (apPoly_deriv_isRoot_iff a d hd m w).mp (hz_eq.symm ▸ hz)
  have huv : u < v := by rw [← hx_eq, ← hy_eq] at hxy; nlinarith
  have hvw : v < w := by rw [← hy_eq, ← hz_eq] at hyz; nlinarith
  have hconsec' : ∀ t, (stdPoly m).derivative.IsRoot t → t ≤ u ∨ t = v ∨ w ≤ t := by
    intro t ht
    have ht' := (apPoly_deriv_isRoot_iff a d hd m t).mpr ht
    rcases hconsec (a + d * t) ht' with h1 | h2 | h3
    · left; rw [← hx_eq] at h1; nlinarith
    · right; left; rw [← hy_eq] at h2; nlinarith
    · right; right; rw [← hz_eq] at h3; nlinarith
  constructor
  · intro hright
    have hr' : (m : ℝ) / 2 ≤ (u + v) / 2 := by rw [← hx_eq, ← hy_eq] at hright; nlinarith
    have hgap := stdPoly_gaps_increase_right m u v w huv hvw hu hv hw hconsec' hr'
    rw [← hx_eq, ← hy_eq, ← hz_eq]; nlinarith
  · intro hleft
    have hu' : (stdPoly m).derivative.IsRoot ((m : ℝ) - w) :=
      (stdPoly_deriv_isRoot_reflect m w).mpr hw
    have hv' : (stdPoly m).derivative.IsRoot ((m : ℝ) - v) :=
      (stdPoly_deriv_isRoot_reflect m v).mpr hv
    have hw' : (stdPoly m).derivative.IsRoot ((m : ℝ) - u) :=
      (stdPoly_deriv_isRoot_reflect m u).mpr hu
    have hconsec_ref : ∀ t, (stdPoly m).derivative.IsRoot t →
        t ≤ (m : ℝ) - w ∨ t = (m : ℝ) - v ∨ (m : ℝ) - u ≤ t := by
      intro t ht
      have ht' := (stdPoly_deriv_isRoot_reflect m t).mpr ht
      rcases hconsec' ((m : ℝ) - t) ht' with h1 | h2 | h3
      · right; right; linarith
      · right; left; linarith
      · left; linarith
    have hr' : (m : ℝ) / 2 ≤ (((m : ℝ) - w) + ((m : ℝ) - v)) / 2 := by
      rw [← hy_eq, ← hz_eq] at hleft; nlinarith
    have hgap := stdPoly_gaps_increase_right m ((m : ℝ) - w) ((m : ℝ) - v) ((m : ℝ) - u)
      (by linarith) (by linarith) hu' hv' hw' hconsec_ref hr'
    rw [← hx_eq, ← hy_eq, ← hz_eq]; nlinarith

end InverseIndexMap

end MathlibExt.Analysis.Polynomial.ArithmeticRootsCriticalGaps
