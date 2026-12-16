/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Symmetric elimination of a bordered matrix

A symmetric matrix `S` indexed by `Fin (n + 1)` is its leading block `B` (indices `castSucc`)
bordered by a last row and column `u` and a corner `c`. If symmetric elimination of `B` succeeds
with pivots `p`, and `X` is a matrix with `B X = d I` for a scalar `d ≠ 0` (so `X = d B⁻¹`; the
adjugate is one such matrix), then elimination of `S` runs through the same pivots and ends with
the pivot `(c d − uᵀ X u) / d`, the Schur complement `c − uᵀ B⁻¹ u` of `B`:

* `ldlPivots_border`: `ldlPivots S = some (Fin.snoc p ((c d − uᵀ X u) / d))` when that last pivot
  is not zero.

This lets a search that tests many matrices sharing a leading block eliminate the shared block
once: each bordered matrix then costs one quadratic form `uᵀ X u`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix

namespace MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

variable {K : Type*} [Field K]

/-- The leading block of a matrix indexed by `Fin (n + 1)`. -/
def leadBlock {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  S.submatrix Fin.castSucc Fin.castSucc

/-- The border of a matrix indexed by `Fin (n + 1)`: its last row, without the corner. -/
def borderRow {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Fin n → K :=
  fun i => S (Fin.last n) (Fin.castSucc i)

/-- The last pivot of the bordered matrix, times `d`: `c d − uᵀ X u`. -/
def borderNum {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (X : Matrix (Fin n) (Fin n) K)
    (d : K) : K :=
  S (Fin.last n) (Fin.last n) * d - borderRow S ⬝ᵥ (X *ᵥ borderRow S)

theorem leadBlock_schurStep {n : ℕ} (S : Matrix (Fin (n + 2)) (Fin (n + 2)) K) :
    leadBlock (schurStep S) = schurStep (leadBlock S) := by
  ext i j
  simp only [leadBlock, schurStep, Matrix.submatrix_apply, Matrix.of_apply]
  rfl

/-- Elimination of the first index of `B` with `B X = d I` keeps `X` on the remaining indices. -/
theorem schurStep_mul_tail {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (d : K) (hb : B 0 0 ≠ 0) (h : B * X = d • 1) :
    schurStep B * X.submatrix Fin.succ Fin.succ = d • 1 := by
  ext i j
  have h1 := congrFun (congrFun h i.succ) j.succ
  have h0 := congrFun (congrFun h 0) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h1 h0
  simp only [Matrix.smul_apply, Matrix.one_apply, Fin.succ_inj, smul_eq_mul] at h1 h0
  simp only [(Fin.succ_ne_zero j).symm, ite_false, mul_zero] at h0
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, schurStep,
    Matrix.of_apply, Matrix.submatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have e1 : (∑ x : Fin n, B i.succ 0 * B 0 x.succ / B 0 0 * X x.succ j.succ)
      = B i.succ 0 / B 0 0 * ∑ x : Fin n, B 0 x.succ * X x.succ j.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1, show ∑ x : Fin n, B 0 x.succ * X x.succ j.succ = - (B 0 0 * X 0 j.succ) by
    linear_combination h0]
  rw [show ∑ x : Fin n, B i.succ x.succ * X x.succ j.succ
      = d * (if i = j then 1 else 0) - B i.succ 0 * X 0 j.succ by linear_combination h1]
  field_simp
  ring

/-- `X B = d I` from `B X = d I` and `d ≠ 0`. -/
theorem mul_eq_smul_one_comm {n : ℕ} {B X : Matrix (Fin n) (Fin n) K} {d : K} (hd : d ≠ 0)
    (h : B * X = d • 1) : X * B = d • 1 := by
  have h1 : B * (d⁻¹ • X) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  rw [← one_smul K (X * B), ← mul_inv_cancel₀ hd, mul_smul, h2]

/-- The last pivot is unchanged by one elimination step. -/
theorem borderNum_schurStep {n : ℕ} (S : Matrix (Fin (n + 2)) (Fin (n + 2)) K)
    (hS : ∀ i j, S i j = S j i) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {d : K} (hd : d ≠ 0)
    (hb : S 0 0 ≠ 0) (h : leadBlock S * X = d • 1) :
    borderNum (schurStep S) (X.submatrix Fin.succ Fin.succ) d = borderNum S X d := by
  have hXB := mul_eq_smul_one_comm hd h
  set B := leadBlock S with hBdef
  set u := borderRow S with hudef
  have hB00 : B 0 0 = S 0 0 := rfl
  have hb' : B 0 0 ≠ 0 := hb
  have hBsym : ∀ i j, B i j = B j i := fun i j => hS _ _
  have hu0 : S 0 (Fin.last (n + 1)) = u 0 := by rw [hS]; rfl
  -- the new border
  have hv : ∀ i : Fin n, borderRow (schurStep S) i = u i.succ - u 0 * B 0 i.succ / B 0 0 := by
    intro i
    simp only [borderRow, schurStep, Matrix.of_apply, hudef, hBdef, leadBlock,
      Matrix.submatrix_apply]
    rw [Fin.succ_last, Fin.succ_castSucc]
    rfl
  have hc : schurStep S (Fin.last n) (Fin.last n)
      = S (Fin.last (n + 1)) (Fin.last (n + 1)) - u 0 * u 0 / B 0 0 := by
    simp only [schurStep, Matrix.of_apply, Fin.succ_last]
    rw [hu0]; rfl
  set w := X *ᵥ u with hwdef
  -- step A: `X'` applied to the new border is the tail of `w`
  have hA : ∀ i : Fin n, ∑ j : Fin n, X i.succ j.succ * borderRow (schurStep S) j = w i.succ := by
    intro i
    have e := congrFun (congrFun hXB i.succ) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at e
    simp only [Matrix.smul_apply, Matrix.one_apply, Fin.succ_ne_zero, ite_false, smul_eq_mul,
      mul_zero] at e
    have ew : w i.succ = X i.succ 0 * u 0 + ∑ j : Fin n, X i.succ j.succ * u j.succ := by
      rw [hwdef, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [hv, mul_sub]
    rw [Finset.sum_sub_distrib, ew]
    have e2 : ∑ j : Fin n, X i.succ j.succ * (u 0 * B 0 j.succ / B 0 0)
        = u 0 / B 0 0 * ∑ j : Fin n, X i.succ j.succ * B j.succ 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hBsym j.succ 0]; ring
    rw [e2, show ∑ j : Fin n, X i.succ j.succ * B j.succ 0 = - (X i.succ 0 * B 0 0) by
      linear_combination e]
    field_simp
    ring
  -- step B
  have eBw : B 0 0 * w 0 + ∑ i : Fin n, B 0 i.succ * w i.succ = d * u 0 := by
    have e : (B *ᵥ w) 0 = d * u 0 := by
      rw [hwdef, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e
    exact e
  have huw : u ⬝ᵥ w = u 0 * w 0 + ∑ i : Fin n, u i.succ * w i.succ := by
    rw [dotProduct, Fin.sum_univ_succ]
  unfold borderNum
  rw [hc]
  have hq : borderRow (schurStep S) ⬝ᵥ (X.submatrix Fin.succ Fin.succ *ᵥ borderRow (schurStep S))
      = u ⬝ᵥ w - d * u 0 * u 0 / B 0 0 := by
    have : X.submatrix Fin.succ Fin.succ *ᵥ borderRow (schurStep S) = fun i => w i.succ := by
      funext i; rw [← hA i]; rfl
    rw [this, dotProduct]
    simp only [hv, sub_mul, Finset.sum_sub_distrib]
    have e3 : ∑ i : Fin n, u 0 * B 0 i.succ / B 0 0 * w i.succ
        = u 0 / B 0 0 * ∑ i : Fin n, B 0 i.succ * w i.succ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e3, show ∑ i : Fin n, B 0 i.succ * w i.succ = d * u 0 - B 0 0 * w 0 by
      linear_combination eBw, huw]
    field_simp
    ring
  rw [hq, ← hwdef, ← hudef]
  field_simp
  ring

theorem schurStep_symm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ∀ i j, A i j = A j i) : ∀ i j, schurStep A i j = schurStep A j i := fun i j => by
  simp only [schurStep, Matrix.of_apply]
  rw [hA i.succ j.succ, hA i.succ 0, hA 0 j.succ]
  ring

/-- **Elimination of a bordered matrix.** If elimination of the leading block `B` of a symmetric
`S` succeeds with pivots `p` and `B X = d I` with `d ≠ 0`, then elimination of `S` gives the
pivots `p` followed by `(c d − uᵀ X u) / d`, provided this last pivot is not zero. -/
theorem ldlPivots_border [DecidableEq K] :
    ∀ {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) K), (∀ i j, S i j = S j i) →
    ∀ {p : Fin n → K} (X : Matrix (Fin n) (Fin n) K) {d : K}, d ≠ 0 →
    ldlPivots (leadBlock S) = some p → leadBlock S * X = d • 1 → borderNum S X d ≠ 0 →
    ldlPivots S = some (Fin.snoc p (borderNum S X d / d))
  | 0, S, _, p, X, d, hd, _, _, hq => by
    have hq' : S 0 0 ≠ 0 := by
      intro h0
      apply hq
      simp [borderNum, h0, Fin.last]
    have hnum : borderNum S X d = S 0 0 * d := by simp [borderNum, Fin.last, dotProduct]
    rw [ldlPivots, ite_cond_eq_false _ _ (eq_false hq'), hnum, mul_div_cancel_right₀ _ hd]
    simp only [ldlPivots, Option.map_some]
    congr 1
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  | n + 1, S, hS, p, X, d, hd, hp, hX, hq => by
    have hp' := hp
    rw [ldlPivots] at hp'
    split_ifs at hp' with hb
    obtain ⟨p', hp'', rfl⟩ := Option.map_eq_some_iff.mp hp'
    have hb' : S 0 0 ≠ 0 := hb
    have ih := ldlPivots_border (schurStep S) (schurStep_symm S hS) (X.submatrix Fin.succ Fin.succ)
      hd (by rw [leadBlock_schurStep]; exact hp'')
      (by rw [leadBlock_schurStep]; exact schurStep_mul_tail _ X d hb hX)
      (by rw [borderNum_schurStep S hS X hd hb' hX]; exact hq)
    rw [borderNum_schurStep S hS X hd hb' hX] at ih
    rw [ldlPivots, ite_cond_eq_false _ _ (eq_false hb'), ih, Option.map_some]
    congr 1
    rw [Fin.cons_snoc_eq_snoc_cons]
    rfl

end MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia
