/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutation of Forsgård–Shapiro's parity bound (Katkova–Shapiro–Vishnyakova 2024)

We construct the integer-scaled degree-15 polynomial
`Q₁₅(x) = (x + 1)¹³ (38 x² - 89 x + 83)` of Katkova, Shapiro and Vishnyakova
(*In search of Newton-type inequalities*, J. Math. Anal. Appl. 538 (2024), 128349, §5).
All 16 coefficients are positive, `Q₁₅` has at least 13 real roots counted with multiplicity
(`-1` of multiplicity 13), and the Turán differences `c_k = a_k² - a_{k-1} a_{k+1}` are
nonnegative precisely on `{0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15}`, giving only 11 parity
changes.
-/

namespace MathlibExt.Algebra.ForsgardShapiroRefutation

open Polynomial

private def q15CoeffNat : ℕ → ℕ
  | 0 => 83
  | 1 => 990
  | 2 => 5355
  | 3 => 17290
  | 4 => 36855
  | 5 => 54054
  | 6 => 55055
  | 7 => 38610
  | 8 => 19305
  | 9 => 10010
  | 10 => 9009
  | 11 => 8190
  | 12 => 5005
  | 13 => 1890
  | 14 => 405
  | 15 => 38
  | _ => 0

private noncomputable def q15Poly : ℝ[X] :=
  C 83 + C 990 * X + C 5355 * X ^ 2 + C 17290 * X ^ 3 + C 36855 * X ^ 4 + C 54054 * X ^ 5 +
    C 55055 * X ^ 6 + C 38610 * X ^ 7 + C 19305 * X ^ 8 + C 10010 * X ^ 9 + C 9009 * X ^ 10 +
    C 8190 * X ^ 11 + C 5005 * X ^ 12 + C 1890 * X ^ 13 + C 405 * X ^ 14 + C 38 * X ^ 15

private lemma q15Poly_coeff (k : ℕ) : q15Poly.coeff k = (q15CoeffNat k : ℝ) := by
  simp only [q15Poly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp [q15CoeffNat]

private lemma q15Poly_natDegree : q15Poly.natDegree = 15 := by
  refine le_antisymm ?_ ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [q15Poly_coeff]
    have h0 : q15CoeffNat k = 0 := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | omega | rfl
    simp [h0]
  · refine le_natDegree_of_ne_zero ?_
    rw [q15Poly_coeff]
    norm_num [q15CoeffNat]

private lemma q15Poly_eq_factored :
    q15Poly = (X + 1) ^ 13 * (38 * X ^ 2 - 89 * X + 83) := by
  simp only [q15Poly, map_ofNat]
  ring

private lemma q15Poly_nonneg_filter :
    ((Finset.range (q15Poly.natDegree + 1)).filter fun k =>
      0 ≤ q15Poly.coeff k ^ 2 -
        (if k = 0 then 0 else q15Poly.coeff (k - 1)) * q15Poly.coeff (k + 1)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15} := by
  rw [q15Poly_natDegree]
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hcd⟩
    interval_cases k
    all_goals
      simp only [q15Poly_coeff, q15CoeffNat, Nat.cast_ofNat] at hcd
      first | decide | norm_num at hcd
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals
      refine ⟨by decide, ?_⟩
      simp only [q15Poly_coeff, q15CoeffNat, Nat.cast_ofNat]
      norm_num

@[expose] public section

/-- **Katkova–Shapiro–Vishnyakova counterexample to Forsgård–Shapiro's parity bound.**
`Q₁₅(x) = (x + 1)¹³ (38 x² - 89 x + 83)` has all 16 coefficients positive, at least 13 real roots
counted with multiplicity, and only 11 parity changes in its sequence of nonnegative Turán
difference indices. -/
public theorem exists_counterexample :
    ∃ f : ℝ[X], (∀ k ≤ f.natDegree, 0 < f.coeff k) ∧
      let l := ((Finset.range (f.natDegree + 1)).filter fun k =>
        0 ≤ f.coeff k ^ 2 - (if k = 0 then 0 else f.coeff (k - 1)) * f.coeff (k + 1)).sort (· ≤ ·)
      ((l.zip l.tail).filter fun q => q.1 % 2 ≠ q.2 % 2).length < Multiset.card f.roots := by
  refine ⟨q15Poly, ?_, ?_⟩
  · intro k hk
    rw [q15Poly_natDegree] at hk
    rw [q15Poly_coeff]
    interval_cases k <;> norm_num [q15CoeffNat]
  · dsimp only
    rw [q15Poly_nonneg_filter]
    have hset :
        ({0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15} : Finset ℕ) =
          [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15].toFinset := by
      ext k; simp
    have hsort :
        ({0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15} : Finset ℕ).sort (· ≤ ·) =
          [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15] := by
      rw [hset]
      exact (List.toFinset_sort (r := (· ≤ ·)) (by decide)).mpr (by decide)
    rw [hsort]
    have hlen :
        (([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15].zip
            [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15].tail).filter
          fun q => q.1 % 2 ≠ q.2 % 2).length = 11 := by decide
    rw [hlen]
    have hne : q15Poly ≠ 0 := by
      intro h0
      have hc := q15Poly_coeff 15
      rw [h0, coeff_zero] at hc
      norm_num [q15CoeffNat] at hc
    have hdvd : (X + 1 : ℝ[X]) ^ 13 ∣ q15Poly :=
      ⟨38 * X ^ 2 - 89 * X + 83, q15Poly_eq_factored⟩
    have hle : ((X + 1 : ℝ[X]) ^ 13).roots ≤ q15Poly.roots :=
      roots.le_of_dvd hne hdvd
    have hcard : Multiset.card ((X + 1 : ℝ[X]) ^ 13).roots = 13 := by
      rw [show (X + 1 : ℝ[X]) = X - C (-1) by simp, roots_pow, roots_X_sub_C,
        Multiset.nsmul_singleton, Multiset.card_replicate]
    have h13 : 13 ≤ Multiset.card q15Poly.roots := by
      rw [← hcard]
      exact Multiset.card_le_card hle
    omega

end

end MathlibExt.Algebra.ForsgardShapiroRefutation
