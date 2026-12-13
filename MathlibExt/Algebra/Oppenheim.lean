/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Oppenheim's inequality for Hadamard products (1930)

We prove Oppenheim's inequality: for real positive semidefinite matrices `A` and `B`,
`det(A) · ∏ᵢ B_{ii} ≤ det(A ⊙ B)`.

The proof proceeds by induction on the matrix dimension via 1-row/column Schur complements:
1. First we establish determinant monotonicity `det(P) ≤ det(P + Q)` for PSD matrices `P, Q`
   via spectral factorization `P = C Cᴴ` and `det(1 + M) = ∏ (1 + λᵢ) ≥ 1`.
2. In the inductive step for `Fin (k + 1) ≃ Fin k ⊕ Unit`, if either bottom-right entry vanishes
   the LHS is `0 ≤ det(A ⊙ B)` by the Schur product theorem. Otherwise both bottom-right entries
   `a, b > 0` are invertible, and the Schur complement of `A ⊙ B` decomposes as
   `(A_S ⊙ B₁₁) + (a⁻¹ • A₁₂ A₁₂ᴴ) ⊙ B_S`, a sum of two PSD matrices. Applying determinant
   monotonicity and the induction hypothesis to `A_S` and `B₁₁` yields the inequality.
-/

namespace MathlibExt.Algebra.Oppenheim

open Matrix
open scoped MatrixOrder

private lemma det_le_det_add_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    P.det ≤ (P + Q).det := by
  by_cases hdet : P.det = 0
  · rw [hdet]
    exact (hP.add hQ).det_nonneg
  · have hP_pd : P.PosDef := hP.posDef_iff_det_ne_zero.mpr hdet
    let U : Matrix n n ℝ := hP.1.eigenvectorUnitary
    let lam : n → ℝ := hP.1.eigenvalues
    have hlam : ∀ i, 0 < lam i := hP_pd.eigenvalues_pos
    have hU_mul : U * Uᴴ = 1 := by
      simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
    have hP_spec : P = U * diagonal lam * Uᴴ := by
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_real_eq_id, Function.id_comp] using hP.1.spectral_theorem
    let D : Matrix n n ℝ := diagonal fun i => Real.sqrt (lam i)
    let Dinv : Matrix n n ℝ := diagonal fun i => (Real.sqrt (lam i))⁻¹
    have hD_sq : D * D = diagonal lam := by
      rw [diagonal_mul_diagonal]
      congr 1; funext i
      exact Real.mul_self_sqrt (hlam i).le
    have hD_inv : D * Dinv = 1 := by
      rw [diagonal_mul_diagonal]
      have h1 : (fun i => Real.sqrt (lam i) * (Real.sqrt (lam i))⁻¹) = fun _ => 1 := by
        funext i
        exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hlam i))
      rw [h1, diagonal_one]
    have hD_herm : Dᴴ = D := by
      simp [D]
    let C : Matrix n n ℝ := U * D
    let Cinv : Matrix n n ℝ := Dinv * Uᴴ
    have hCCinv : C * Cinv = 1 := by
      calc
        C * Cinv = U * (D * Dinv) * Uᴴ := by simp [C, Cinv, Matrix.mul_assoc]
        _ = U * Uᴴ := by rw [hD_inv, Matrix.mul_one]
        _ = 1 := hU_mul
    have hCCh : C * Cᴴ = P := by
      calc
        C * Cᴴ = (U * D) * (Dᴴ * Uᴴ) := by rw [conjTranspose_mul]
        _ = U * (D * D) * Uᴴ := by rw [hD_herm]; simp only [Matrix.mul_assoc]
        _ = U * diagonal lam * Uᴴ := by rw [hD_sq]
        _ = P := hP_spec.symm
    let M : Matrix n n ℝ := Cinv * Q * Cinvᴴ
    have hM : M.PosSemidef := hQ.mul_mul_conjTranspose_same Cinv
    have hPQ : C * (1 + M) * Cᴴ = P + Q := by
      calc
        C * (1 + M) * Cᴴ = C * Cᴴ + (C * Cinv) * Q * (C * Cinv)ᴴ := by
          simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, conjTranspose_mul,
            Matrix.mul_assoc]
        _ = P + Q := by
          rw [hCCh, hCCinv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hdet_PQ : (P + Q).det = P.det * (1 + M).det := by
      rw [← hPQ, det_mul, det_mul, mul_right_comm, ← det_mul, hCCh]
    let V : Matrix n n ℝ := hM.1.eigenvectorUnitary
    let mu : n → ℝ := hM.1.eigenvalues
    have hV_mul : V * Vᴴ = 1 := by
      simpa only [V, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    have hM_spec : M = V * diagonal mu * Vᴴ := by
      simpa only [V, mu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_real_eq_id, Function.id_comp] using hM.1.spectral_theorem
    have h1M : 1 + M = V * diagonal (fun i => 1 + mu i) * Vᴴ := by
      have hdiag : (diagonal (fun _ : n => (1 : ℝ)) + diagonal mu) =
          diagonal (fun i => 1 + mu i) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      calc
        1 + M = V * diagonal (fun _ : n => (1 : ℝ)) * Vᴴ + V * diagonal mu * Vᴴ := by
          rw [diagonal_one, Matrix.mul_one, hV_mul, hM_spec]
        _ = V * (diagonal (fun _ : n => (1 : ℝ)) + diagonal mu) * Vᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
        _ = V * diagonal (fun i => 1 + mu i) * Vᴴ := by rw [hdiag]
    have h1M_det : 1 ≤ (1 + M).det := by
      rw [h1M, det_mul, det_mul, mul_right_comm, ← det_mul, hV_mul, det_one, one_mul, det_diagonal]
      suffices ∀ s : Finset n, 1 ≤ ∏ i ∈ s, (1 + mu i) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (by linarith [hM.eigenvalues_nonneg a]) ih
    rw [hdet_PQ]
    exact le_mul_of_one_le_right hP.det_nonneg h1M_det

private lemma det_eq_zero_of_diag_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {i : n} (hi : A i i = 0) : A.det = 0 := by
  by_contra hne
  have hpd : A.PosDef := hA.posDef_iff_det_ne_zero.mpr hne
  have hv : (Pi.single i (1 : ℝ) : n → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 i
    simp at this
  have hpos := hpd.dotProduct_mulVec_pos hv
  have hval : star (Pi.single i (1 : ℝ)) ⬝ᵥ A *ᵥ Pi.single i (1 : ℝ) = A i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hval, hi] at hpos
  exact lt_irrefl 0 hpos

private lemma fromBlocks_eq_self {k : ℕ} {A : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ}
    (hH : A.IsHermitian) :
    A = fromBlocks (A.submatrix Sum.inl Sum.inl) (A.submatrix Sum.inl Sum.inr)
      (A.submatrix Sum.inl Sum.inr)ᴴ (A.submatrix Sum.inr Sum.inr) := by
  ext i j
  cases i <;> cases j
  · rfl
  · rfl
  · simpa [conjTranspose_apply] using (hH.apply _ _).symm
  · rfl

private lemma hadamard_fromBlocks {m n : Type*} (A₁₁ B₁₁ : Matrix m m ℝ)
    (A₁₂ B₁₂ : Matrix m n ℝ) (A₂₁ B₂₁ : Matrix n m ℝ) (A₂₂ B₂₂ : Matrix n n ℝ) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ ⊙ fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks (A₁₁ ⊙ B₁₁) (A₁₂ ⊙ B₁₂) (A₂₁ ⊙ B₂₁) (A₂₂ ⊙ B₂₂) := by
  ext i j
  cases i <;> cases j <;> rfl

private lemma oppenheim_fin : ∀ (k : ℕ) {A B : Matrix (Fin k) (Fin k) ℝ},
    A.PosSemidef → B.PosSemidef → A.det * ∏ i, B i i ≤ (A ⊙ B).det
  | 0, A, B, _, _ => by
    simp [Matrix.det_isEmpty]
  | k + 1, A, B, hA, hB => by
    let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
        invFun := fun i =>
          if h : i.val < k then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
        left_inv := by
          rintro (i | ⟨⟩)
          · simp [i.isLt]
          · simp
        right_inv := by
          intro i
          by_cases h : i.val < k
          · simp [h]
          · have hi : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
            simp [hi] }
    let A' : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := A.submatrix e e
    let B' : Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℝ := B.submatrix e e
    have hA' : A'.PosSemidef := hA.submatrix e
    have hB' : B'.PosSemidef := hB.submatrix e
    have hdetA : A'.det = A.det := det_submatrix_equiv_self e A
    have hdetAB : (A' ⊙ B').det = (A ⊙ B).det := by
      have hsub : A' ⊙ B' = (A ⊙ B).submatrix e e := by ext i j; rfl
      rw [hsub, det_submatrix_equiv_self e (A ⊙ B)]
    have hprodB : ∏ x : Fin k ⊕ Unit, B' x x = ∏ i : Fin (k + 1), B i i :=
      Equiv.prod_comp e fun i => B i i
    rw [← hdetA, ← hdetAB, ← hprodB]
    let a : ℝ := A' (Sum.inr ()) (Sum.inr ())
    let b : ℝ := B' (Sum.inr ()) (Sum.inr ())
    by_cases ha : a = 0
    · rw [det_eq_zero_of_diag_eq_zero hA' ha, zero_mul]
      exact (hA'.hadamard hB').det_nonneg
    · by_cases hb : b = 0
      · have hprod0 : ∏ x : Fin k ⊕ Unit, B' x x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (Sum.inr ())) hb
        rw [hprod0, mul_zero]
        exact (hA'.hadamard hB').det_nonneg
      · have ha_pos : 0 < a := lt_of_le_of_ne hA'.diag_nonneg (Ne.symm ha)
        have hb_pos : 0 < b := lt_of_le_of_ne hB'.diag_nonneg (Ne.symm hb)
        have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
        let A₁₁ := A'.submatrix Sum.inl Sum.inl
        let A₁₂ := A'.submatrix Sum.inl Sum.inr
        let A₂₂ := A'.submatrix Sum.inr Sum.inr
        let B₁₁ := B'.submatrix Sum.inl Sum.inl
        let B₁₂ := B'.submatrix Sum.inl Sum.inr
        let B₂₂ := B'.submatrix Sum.inr Sum.inr
        have hA'_blk : A' = fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ := fromBlocks_eq_self hA'.isHermitian
        have hB'_blk : B' = fromBlocks B₁₁ B₁₂ B₁₂ᴴ B₂₂ := fromBlocks_eq_self hB'.isHermitian
        have hA₂₂_diag : A₂₂ = diagonal (fun _ : Unit => a) := by
          ext ⟨⟩ ⟨⟩; rfl
        have hB₂₂_diag : B₂₂ = diagonal (fun _ : Unit => b) := by
          ext ⟨⟩ ⟨⟩; rfl
        have hAB₂₂_diag : A₂₂ ⊙ B₂₂ = diagonal (fun _ : Unit => a * b) := by
          ext ⟨⟩ ⟨⟩; rfl
        let _ : Invertible A₂₂ :=
          ⟨diagonal (fun _ => a⁻¹),
            by rw [hA₂₂_diag, diagonal_mul_diagonal]; ext ⟨⟩ ⟨⟩; simp [ha],
            by rw [hA₂₂_diag, diagonal_mul_diagonal]; ext ⟨⟩ ⟨⟩; simp [ha]⟩
        let _ : Invertible B₂₂ :=
          ⟨diagonal (fun _ => b⁻¹),
            by rw [hB₂₂_diag, diagonal_mul_diagonal]; ext ⟨⟩ ⟨⟩; simp [hb],
            by rw [hB₂₂_diag, diagonal_mul_diagonal]; ext ⟨⟩ ⟨⟩; simp [hb]⟩
        let _ : Invertible (A₂₂ ⊙ B₂₂) :=
          ⟨diagonal (fun _ => (a * b)⁻¹),
            by rw [hAB₂₂_diag, diagonal_mul_diagonal]; ext ⟨⟩ ⟨⟩; simp; field_simp,
            by rw [hAB₂₂_diag, diagonal_mul_diagonal]; ext ⟨⟩ ⟨⟩; simp; field_simp⟩
        have hA₂₂_pd : A₂₂.PosDef := by
          rw [hA₂₂_diag]; exact posDef_diagonal_iff.mpr fun _ => ha_pos
        have hB₂₂_pd : B₂₂.PosDef := by
          rw [hB₂₂_diag]; exact posDef_diagonal_iff.mpr fun _ => hb_pos
        let AS : Matrix (Fin k) (Fin k) ℝ := A₁₁ - A₁₂ * A₂₂⁻¹ * A₁₂ᴴ
        let BS : Matrix (Fin k) (Fin k) ℝ := B₁₁ - B₁₂ * B₂₂⁻¹ * B₁₂ᴴ
        have hAS : AS.PosSemidef := by
          rw [hA'_blk] at hA'
          exact (PosDef.fromBlocks₂₂ A₁₁ A₁₂ hA₂₂_pd).mp hA'
        have hBS : BS.PosSemidef := by
          rw [hB'_blk] at hB'
          exact (PosDef.fromBlocks₂₂ B₁₁ B₁₂ hB₂₂_pd).mp hB'
        have hB₁₁ : B₁₁.PosSemidef := hB'.submatrix Sum.inl
        have hA₂₂_inv : A₂₂⁻¹ = diagonal (fun _ => a⁻¹) := by
          rw [← invOf_eq_nonsing_inv A₂₂]; rfl
        have hB₂₂_inv : B₂₂⁻¹ = diagonal (fun _ => b⁻¹) := by
          rw [← invOf_eq_nonsing_inv B₂₂]; rfl
        have hAB₂₂_inv : (A₂₂ ⊙ B₂₂)⁻¹ = diagonal (fun _ => (a * b)⁻¹) := by
          rw [← invOf_eq_nonsing_inv (A₂₂ ⊙ B₂₂)]; rfl
        have hA'_det : A'.det = a * AS.det := by
          rw [hA'_blk, det_fromBlocks₂₂, invOf_eq_nonsing_inv]
          have hd : A₂₂.det = a := by rw [hA₂₂_diag, det_diagonal, Fintype.prod_unique]
          rw [hd]
        have hAB'_blk :
            A' ⊙ B' = fromBlocks (A₁₁ ⊙ B₁₁) (A₁₂ ⊙ B₁₂) (A₁₂ ⊙ B₁₂)ᴴ (A₂₂ ⊙ B₂₂) := by
          rw [hA'_blk, hB'_blk, hadamard_fromBlocks]
          congr 1
        have hR_psd : (a⁻¹ • (A₁₂ * A₁₂ᴴ)).PosSemidef :=
          (posSemidef_self_mul_conjTranspose A₁₂).smul (inv_nonneg.mpr ha_pos.le)
        have hschur_eq :
            A₁₁ ⊙ B₁₁ - (A₁₂ ⊙ B₁₂) * ⅟(A₂₂ ⊙ B₂₂) * (A₁₂ ⊙ B₁₂)ᴴ =
              AS ⊙ B₁₁ + (a⁻¹ • (A₁₂ * A₁₂ᴴ)) ⊙ BS := by
          ext i j
          rw [invOf_eq_nonsing_inv]
          dsimp only [AS, BS]
          rw [hA₂₂_inv, hB₂₂_inv, hAB₂₂_inv]
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.hadamard_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            Matrix.conjTranspose_apply, star_trivial, Fintype.sum_unique, ↓reduceIte]
          field_simp
          ring
        have hAB'_det : (A' ⊙ B').det = (a * b) * (AS ⊙ B₁₁ + (a⁻¹ • (A₁₂ * A₁₂ᴴ)) ⊙ BS).det := by
          rw [hAB'_blk, det_fromBlocks₂₂, hschur_eq, hAB₂₂_diag, det_diagonal, Fintype.prod_unique]
        have hmono : (AS ⊙ B₁₁).det ≤ (AS ⊙ B₁₁ + (a⁻¹ • (A₁₂ * A₁₂ᴴ)) ⊙ BS).det :=
          det_le_det_add_of_posSemidef (hAS.hadamard hB₁₁) (hR_psd.hadamard hBS)
        have hih : AS.det * ∏ i : Fin k, B₁₁ i i ≤ (AS ⊙ B₁₁).det :=
          oppenheim_fin k hAS hB₁₁
        have hprod_split : ∏ x : Fin k ⊕ Unit, B' x x = (∏ i : Fin k, B₁₁ i i) * b := by
          rw [Fintype.prod_sum_type,
            Fintype.prod_unique (f := fun x : Unit => B' (Sum.inr x) (Sum.inr x))]
          rfl
        rw [hA'_det, hprod_split, hAB'_det]
        calc
          a * AS.det * ((∏ i : Fin k, B₁₁ i i) * b) =
              (a * b) * (AS.det * ∏ i : Fin k, B₁₁ i i) := by ring
          _ ≤ (a * b) * (AS ⊙ B₁₁).det :=
              mul_le_mul_of_nonneg_left hih hab_pos.le
          _ ≤ (a * b) * (AS ⊙ B₁₁ + (a⁻¹ • (A₁₂ * A₁₂ᴴ)) ⊙ BS).det :=
              mul_le_mul_of_nonneg_left hmono hab_pos.le

@[expose] public section

/-- **Oppenheim's inequality (1930).** For positive semidefinite real matrices `A` and `B`,
`det(A) · ∏ᵢ B_{ii} ≤ det(A ⊙ B)`. -/
public theorem oppenheim_inequality
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * ∏ i, B i i ≤ (A ⊙ B).det := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have hA' : (A.submatrix e e).PosSemidef := hA.submatrix e
  have hB' : (B.submatrix e e).PosSemidef := hB.submatrix e
  have h := oppenheim_fin (Fintype.card n) hA' hB'
  have hdetA : (A.submatrix e e).det = A.det := det_submatrix_equiv_self e A
  have hdetAB : ((A.submatrix e e) ⊙ (B.submatrix e e)).det = (A ⊙ B).det := by
    have hsub : (A.submatrix e e) ⊙ (B.submatrix e e) = (A ⊙ B).submatrix e e := by ext i j; rfl
    rw [hsub, det_submatrix_equiv_self e (A ⊙ B)]
  have hprodB : ∏ i : Fin (Fintype.card n), (B.submatrix e e) i i = ∏ i : n, B i i :=
    Equiv.prod_comp e fun i => B i i
  rwa [hdetA, hdetAB, hprodB] at h

end

end MathlibExt.Algebra.Oppenheim
