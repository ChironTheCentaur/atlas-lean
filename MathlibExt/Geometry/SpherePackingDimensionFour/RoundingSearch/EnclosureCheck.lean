/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.Defs
public import MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Checked eigenvalue enclosures for the rounding search of Lemma D.6

The eigenvalue discards of the search behind Lemma D.6 (`RawPhiGt`, in `RoundingSearch.Defs`)
need enclosures `lo_l ≤ μ_l ≤ hi_l` of the sorted eigenvalues of small symmetric integer
matrices. This file gives a computable test, `rawPhiCheck`, and proves it sound:
`rawPhiGt_of_rawPhiCheck : rawPhiCheck T b lo hi = true → RawPhiGt T b`.

Each end of an enclosure is certified in one of two ways.

* **Gershgorin.** `lo_l ≤ -g` or `g ≤ hi_l`, where `g = rowBound T` is the largest absolute row
  sum, using `abs_sortedEigenvalues_le_of_rowSum_le`.
* **Inertia.** Symmetric elimination of `T - t I` over `ℚ` (`ldlPivots`) succeeds and its number
  `p` of positive pivots satisfies `l < p` (then `t < μ_l`, a lower end `t`) or `p ≤ l` (then
  `μ_l ≤ t`, an upper end `t`), using `lt_sortedEigenvalues_of_ldlPivots` and
  `sortedEigenvalues_le_of_ldlPivots`. A threshold that is not an eigenvalue of any leading
  block never meets a zero pivot; the search uses odd dyadic thresholds, which a symmetric integer
  matrix cannot have as eigenvalues of a leading block (they are algebraic integers).

`eigM_eq_sortedEigenvalues` identifies the package's `eigM` with `sortedEigenvalues`.

For a matrix of letters of size `s` (diagonal `2`, other entries in `{-1, 0, 1}`) the Gershgorin
bound is `s + 1`, and it is attained by `I + J` (`J` the all-ones matrix), whose largest
eigenvalue is `s + 1`. So a Gershgorin upper end must be at least `s + 1`; the end `(2s+1)/2`
is not a valid upper end for such matrices in general.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

variable {n : ℕ}

theorem eigM_eq_sortedEigenvalues (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (l : Fin n) : eigM A hA l.val = sortedEigenvalues hA l := by
  unfold eigM eigN sortedEigenvalues
  simp [l.isLt]

theorem sortedEigenvalues_congr {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : sortedEigenvalues hA = sortedEigenvalues hB := by
  subst h
  rfl

/-- The integer matrix `T` as a rational matrix. -/
def ratZ (T : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := T.map (Int.cast : ℤ → ℚ)

theorem castZ_eq_map_ratZ (T : Matrix (Fin n) (Fin n) ℤ) :
    castZ T = (ratZ T).map (Rat.castHom ℝ) := by
  ext i j
  simp [castZ, ratZ]

/-- The number of positive pivots of symmetric elimination of `T - t I`, or `none` on a zero
pivot. -/
def countAbove (T : Matrix (Fin n) (Fin n) ℤ) (t : ℚ) : Option ℕ :=
  (ldlPivots (ratZ T - t • (1 : Matrix (Fin n) (Fin n) ℚ))).map
    fun d => (univ.filter fun i => 0 < d i).card

/-- The largest absolute row sum of `T` (`0` for the empty matrix). -/
def rowBound (T : Matrix (Fin n) (Fin n) ℤ) : ℕ := univ.sup fun i => ∑ j, (T i j).natAbs

/-- The test of a lower end `t` of the enclosure of `μ_l`. -/
def lowerEndOK (T : Matrix (Fin n) (Fin n) ℤ) (t : ℚ) (l : Fin n) : Bool :=
  decide (t ≤ -(rowBound T : ℚ)) || (countAbove T t).any fun c => decide (l.val < c)

/-- The test of an upper end `t` of the enclosure of `μ_l`. -/
def upperEndOK (T : Matrix (Fin n) (Fin n) ℤ) (t : ℚ) (l : Fin n) : Bool :=
  decide ((rowBound T : ℚ) ≤ t) || (countAbove T t).any fun c => decide (c ≤ l.val)

/-- **The enclosure test.** `T` is symmetric and every end of every enclosure passes. -/
def enclCheck (T : Matrix (Fin n) (Fin n) ℤ) (lo hi : Fin n → ℚ) : Bool :=
  decide (Tᵀ = T) && decide (∀ l, lowerEndOK T (lo l) l = true ∧
    upperEndOK T (hi l) l = true)

/-- **The eigenvalue discard test** of the search: enclosures pass `enclCheck` and the bound
`rawLow lo hi` exceeds `b`. -/
def rawPhiCheck (T : Matrix (Fin n) (Fin n) ℤ) (b : ℚ) (lo hi : Fin n → ℚ) : Bool :=
  enclCheck T lo hi && decide (b < rawLow lo hi)

theorem ratZ_symm {T : Matrix (Fin n) (Fin n) ℤ} (h : ∀ i j, T i j = T j i) (i j : Fin n) :
    ratZ T i j = ratZ T j i := by
  simp [ratZ, h i j]

theorem isHermitian_castZ {T : Matrix (Fin n) (Fin n) ℤ} (h : ∀ i j, T i j = T j i) :
    (castZ T).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [castZ, h i j]

theorem rowSum_castZ_le (T : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    ∑ j, |castZ T i j| ≤ (rowBound T : ℝ) := by
  have h1 : ∑ j, |castZ T i j| = ((∑ j, (T i j).natAbs : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [castZ, Nat.cast_natAbs]
  rw [h1]
  exact_mod_cast Finset.le_sup (f := fun i => ∑ j, (T i j).natAbs) (Finset.mem_univ i)

/-- A lower end that passes `lowerEndOK` is a lower bound for `μ_l`. -/
theorem le_sortedEigenvalues_of_lowerEndOK {T : Matrix (Fin n) (Fin n) ℤ}
    (hsym : ∀ i j, T i j = T j i) (hA : (castZ T).IsHermitian) {t : ℚ} {l : Fin n}
    (h : lowerEndOK T t l = true) : (t : ℝ) ≤ sortedEigenvalues hA l := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hg := abs_sortedEigenvalues_le_of_rowSum_le hA (rowBound T) (rowSum_castZ_le T) l
    have ht : (t : ℝ) ≤ -(rowBound T : ℝ) := by exact_mod_cast of_decide_eq_true h
    linarith [neg_abs_le (sortedEigenvalues hA l)]
  · cases hc : countAbove T t with
    | none => rw [hc] at h; simp at h
    | some c =>
    rw [hc] at h
    have hlc : _ = true := h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hB : ((ratZ T).map (Rat.castHom ℝ)).IsHermitian := by
      rw [← castZ_eq_map_ratZ]; exact hA
    rw [sortedEigenvalues_congr (castZ_eq_map_ratZ T) hA hB]
    exact (lt_sortedEigenvalues_of_ldlPivots (ratZ T) (ratZ_symm hsym) hB t hd l
      (of_decide_eq_true hlc)).le

/-- An upper end that passes `upperEndOK` is an upper bound for `μ_l`. -/
theorem sortedEigenvalues_le_of_upperEndOK {T : Matrix (Fin n) (Fin n) ℤ}
    (hsym : ∀ i j, T i j = T j i) (hA : (castZ T).IsHermitian) {t : ℚ} {l : Fin n}
    (h : upperEndOK T t l = true) : sortedEigenvalues hA l ≤ (t : ℝ) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have hg := abs_sortedEigenvalues_le_of_rowSum_le hA (rowBound T) (rowSum_castZ_le T) l
    have ht : (rowBound T : ℝ) ≤ (t : ℝ) := by exact_mod_cast of_decide_eq_true h
    linarith [le_abs_self (sortedEigenvalues hA l)]
  · cases hc : countAbove T t with
    | none => rw [hc] at h; simp at h
    | some c =>
    rw [hc] at h
    have hlc : _ = true := h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hB : ((ratZ T).map (Rat.castHom ℝ)).IsHermitian := by
      rw [← castZ_eq_map_ratZ]; exact hA
    rw [sortedEigenvalues_congr (castZ_eq_map_ratZ T) hA hB]
    exact sortedEigenvalues_le_of_ldlPivots (ratZ T) (ratZ_symm hsym) hB t hd l
      (of_decide_eq_true hlc)

/-- **Soundness of the enclosure test.** -/
theorem eigEncl_of_enclCheck {T : Matrix (Fin n) (Fin n) ℤ} {lo hi : Fin n → ℚ}
    (h : enclCheck T lo hi = true) : EigEncl T lo hi := by
  simp only [enclCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hT, hends⟩ := h
  have hsym : ∀ i j, T i j = T j i := fun i j => by
    rw [← Matrix.transpose_apply T j i, hT]
  refine ⟨isHermitian_castZ hsym, fun l => ?_⟩
  rw [eigM_eq_sortedEigenvalues]
  exact ⟨le_sortedEigenvalues_of_lowerEndOK hsym _ (hends l).1,
    sortedEigenvalues_le_of_upperEndOK hsym _ (hends l).2⟩

/-- **Soundness of the eigenvalue discard test.** -/
theorem rawPhiGt_of_rawPhiCheck {T : Matrix (Fin n) (Fin n) ℤ} {b : ℚ} {lo hi : Fin n → ℚ}
    (h : rawPhiCheck T b lo hi = true) : RawPhiGt T b := by
  simp only [rawPhiCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨lo, hi, eigEncl_of_enclCheck h.1, h.2⟩

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
