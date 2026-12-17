/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The integer Bareiss count equals `countAbove`

`countAboveZ_sound` (in `RoundingSearch.BareissCount`) shows that when the fraction-free count
`countAboveZ T a e` succeeds it agrees with the rational count `countAbove T (a / 2^e)`. Every
exact division of a Bareiss step is checked when it is computed, so on its own that is a one-way
statement: a failed division would make `countAboveZ` return `none` where `countAbove` succeeds.

This file proves that no division ever fails, so the two counts are equal as `Option ℕ`:

* `det_eq_mul_det_schurStep`: `det A = A₀₀ * det (schurStep A)` when `A₀₀ ≠ 0`;
* `schurStep_submatrix`: a Schur step commutes with taking a submatrix that keeps index `0`;
* `bareissD_isSome_of_ldlPivots`: the invariant "`prev · c^m · det` of every `m × m` submatrix
  of the rational stage matrix is an integer" passes from one stage to the next, and it makes
  every division of the next Bareiss step exact (Sylvester's identity, without minors indexed by
  sets), so elimination over `ℤ` succeeds whenever elimination over `ℚ` does;
* `countAboveZ_eq_countAbove`: `countAboveZ T a e = countAbove T (a / 2^e)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

namespace MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-- The unit lower-triangular matrix that clears column `0` below the pivot `A 0 0`. -/
def clearCol0 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then -(A i 0 / A 0 0) else 0

theorem det_clearCol0 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    (clearCol0 A).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [clearCol0]
  · intro i j hij
    have hij' : i < j := hij
    have hne : i ≠ j := ne_of_lt hij'
    have hj : j ≠ 0 := by
      intro h; subst h; exact absurd hij' (Fin.not_lt_zero i)
    simp [clearCol0, hne, hj]

theorem clearCol0_mul_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (j : Fin (n + 1)) : (clearCol0 A * A) 0 j = A 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have h0 : ∀ x : Fin n, (0 : Fin (n + 1)) ≠ x.succ := fun x => (Fin.succ_ne_zero x).symm
  simp [clearCol0, h0]

theorem clearCol0_mul_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (i : Fin n) (j : Fin (n + 1)) :
    (clearCol0 A * A) i.succ j = A i.succ j - A i.succ 0 / A 0 0 * A 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  have hz : ∀ k : Fin n, clearCol0 A i.succ k.succ * A k.succ j =
      if i = k then A i.succ j else 0 := by
    intro k
    by_cases h : i = k
    · subst h; simp [clearCol0]
    · have h' : i.succ ≠ k.succ := fun e => h (Fin.succ_injective _ e)
      simp [clearCol0, h, h', Fin.succ_ne_zero]
  simp only [hz, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [clearCol0, Fin.succ_ne_zero]
  ring

/-- One step of elimination multiplies the determinant by the pivot. -/
theorem det_eq_mul_det_schurStep {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (h0 : A 0 0 ≠ 0) : A.det = A 0 0 * (schurStep A).det := by
  have hdet : A.det = (clearCol0 A * A).det := by
    rw [Matrix.det_mul, det_clearCol0, one_mul]
  rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hcol : ∀ i : Fin n, (clearCol0 A * A) i.succ 0 = 0 := by
    intro i
    rw [clearCol0_mul_succ]
    field_simp
    ring
  simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, clearCol0_mul_zero]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, schurStep, Matrix.of_apply,
    clearCol0_mul_succ]
  ring

/-- A Schur step commutes with taking a submatrix that keeps index `0` in place. -/
theorem schurStep_submatrix {n m : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (f g : Fin m → Fin n) :
    schurStep (A.submatrix (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))) =
      (schurStep A).submatrix f g := by
  ext i j
  simp [schurStep]

/-- `x` is an integer. -/
def IsIntQ (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = x

/-- **Completeness of fraction-free elimination.** If `A = prev c S` over `ℚ`, `prev c^m` times
every `m × m` minor of `S` is an integer, and elimination of `S` over `ℚ` succeeds, then every
division of fraction-free elimination of `A` is exact and it succeeds. -/
theorem bareissD_isSome_of_ldlPivots (c : ℚ) (hc : c ≠ 0) : ∀ {n : ℕ} (prev : ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (S : Matrix (Fin n) (Fin n) ℚ) (p : Fin n → ℚ),
    prev ≠ 0 →
    (∀ i j, (A i j : ℚ) = prev * (c * S i j)) →
    (∀ (m : ℕ) (f g : Fin m → Fin n), IsIntQ (prev * c ^ m * (S.submatrix f g).det)) →
    ldlPivots S = some p → ∃ D, bareissD prev A = some D
  | 0, _, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | n + 1, prev, A, S, p, hp, hAS, hQ, h => by
    have hp' : (prev : ℚ) ≠ 0 := by exact_mod_cast hp
    unfold ldlPivots at h
    split_ifs at h with hS0
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨p', hp'S, -⟩ := h
    have hA0q : (A 0 0 : ℚ) ≠ 0 := by
      rw [hAS]; exact mul_ne_zero hp' (mul_ne_zero hc hS0)
    have hA0 : A 0 0 ≠ 0 := by exact_mod_cast hA0q
    -- the invariant at the next stage
    have hQ' : ∀ (m : ℕ) (f g : Fin m → Fin n),
        IsIntQ ((A 0 0 : ℤ) * c ^ m * ((schurStep S).submatrix f g).det) := by
      intro m f g
      obtain ⟨z, hz⟩ := hQ (m + 1) (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))
      refine ⟨z, ?_⟩
      rw [hz, det_eq_mul_det_schurStep _ (by simpa using hS0), schurStep_submatrix, hAS]
      simp only [Matrix.submatrix_apply, Fin.cons_zero]
      ring
    -- every division of the step is exact
    have hdiv : ∀ i j : Fin n, prev ∣ A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ := by
      intro i j
      obtain ⟨z, hz⟩ := hQ' 1 ![i] ![j]
      refine ⟨z, ?_⟩
      have hd : ((schurStep S).submatrix ![i] ![j]).det = schurStep S i j := by
        rw [Matrix.det_fin_one]; rfl
      rw [hd, pow_one] at hz
      have : ((A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ : ℤ) : ℚ) = prev * z := by
        rw [hz]
        push_cast
        rw [hAS, hAS, hAS, hAS]
        simp only [schurStep, Matrix.of_apply]
        field_simp
      exact_mod_cast this
    obtain ⟨D', hD'⟩ := bareissD_isSome_of_ldlPivots c hc (A 0 0)
      (Matrix.of fun i j => (A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / prev)
      (schurStep S) p' hA0 (fun i j => by
        simp only [Matrix.of_apply, schurStep]
        rw [Int.cast_div (hdiv i j) hp']
        push_cast
        rw [hAS, hAS, hAS, hAS]
        field_simp) hQ' hp'S
    unfold bareissD
    simp only [hA0, hdiv, implies_true, ite_true, ite_false, hD']
    exact ⟨_, rfl⟩

/-- The integer matrix `2^e T - a I` eliminated by `countAboveZ`. -/
theorem bareiss_input_eq {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (e : ℕ)
    (i j : Fin n) :
    (((Matrix.of fun i j => 2 ^ e * T i j - if i = j then a else 0 :
        Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) =
      1 * (2 ^ e * (ratZ T - ((a : ℚ) / 2 ^ e) • (1 : Matrix (Fin n) (Fin n) ℚ)) i j) := by
  simp only [Matrix.of_apply, ratZ, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs
  · push_cast; field_simp
  · simp

/-- **The integer Bareiss count is the rational count**: `countAboveZ T a e` and
`countAbove T (a / 2^e)` are equal, including when a zero pivot makes both `none`. -/
theorem countAboveZ_eq_countAbove {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (e : ℕ) :
    countAboveZ T a e = countAbove T ((a : ℚ) / 2 ^ e) := by
  cases h : countAboveZ T a e with
  | some c => exact (countAboveZ_sound h).symm
  | none =>
    cases h2 : countAbove T ((a : ℚ) / 2 ^ e) with
    | none => rfl
    | some c =>
      exfalso
      unfold countAbove at h2
      simp only [Option.map_eq_some_iff] at h2
      obtain ⟨p, hp, -⟩ := h2
      obtain ⟨D, hD⟩ := bareissD_isSome_of_ldlPivots (2 ^ e) (by positivity) 1 _ _ p one_ne_zero
        (bareiss_input_eq T a e) (fun m f g => by
          refine ⟨(((Matrix.of fun i j => 2 ^ e * T i j - if i = j then a else 0 :
            Matrix (Fin n) (Fin n) ℤ)).submatrix f g).det, ?_⟩
          rw [Int.cast_det]
          have hm : (((Matrix.of fun i j =>
              2 ^ e * T i j - if i = j then a else 0 : Matrix (Fin n) (Fin n) ℤ)).submatrix
                f g).map (Int.cast : ℤ → ℚ) =
              ((2 : ℚ) ^ e) • (ratZ T - ((a : ℚ) / 2 ^ e) •
                (1 : Matrix (Fin n) (Fin n) ℚ)).submatrix f g := by
            ext i j
            simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
            rw [bareiss_input_eq T a e (f i) (g j), one_mul]
          rw [hm, Matrix.det_smul, Fintype.card_fin, Int.cast_one, one_mul]) hp
      unfold countAboveZ at h
      rw [hD] at h
      simp at h

end MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
