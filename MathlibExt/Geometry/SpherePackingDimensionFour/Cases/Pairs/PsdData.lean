/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.MarkedChart
public import MathlibExt.LinearAlgebra.Matrix.DiagonalDominance

/-!
# Positive semidefinite matrices of a marked certificate from a rounded congruence

The matrices `Q_k` and `F_{α,r,k}` of a certificate of Jaswal (2026) are integer matrices `Z` in
units `1/q` (`q = 2¹⁹²`). An exact `LDLᵀ` factorization of such a matrix has entries of up to a
million bits. Instead each matrix is certified by a small integer lower-triangular matrix `P` with
positive diagonal (a rounded, scaled `L⁻¹`): the integer matrix `T = P Zᵀ Pᵀ` is symmetric and
weakly diagonally dominant, hence positive semidefinite
(`Matrix.posSemidef_of_diagonallyDominant`), and `Z` is congruent to it.

The products are computed on lists of rows (`rowsMul`), so the kernel computes each entry of `T`
once.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs

open PackedBernstein Matrix

/-- `k` signed integers packed in fields of width `w` with offset `2 ^ (w - 1)`. -/
def ints (w k z : ℕ) : List ℤ := (unpackN w k z).map fun v => (v : ℤ) - 2 ^ (w - 1)

/-- The `m × m` integer matrix with the entries of `L` row by row. -/
def matOf (m : ℕ) (L : List ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => L.getD (i.val * m + j.val) 0

/-- Dot product of two lists of integers. -/
def dotZ : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotZ as bs
  | _, _ => 0

/-- The rows of a matrix. -/
def rows {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn (X i)

/-- `A Bᵀ` on lists of rows. -/
def rowsMul (A B : List (List ℤ)) : List (List ℤ) :=
  A.map fun a => B.map (dotZ a)

theorem dotZ_ofFn : ∀ {m : ℕ} (f g : Fin m → ℤ),
    dotZ (List.ofFn f) (List.ofFn g) = ∑ k, f k * g k
  | 0, _, _ => by simp [dotZ]
  | m + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, dotZ, dotZ_ofFn, Fin.sum_univ_succ]

theorem rowsMul_rows {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℤ) :
    rowsMul (rows X) (rows Y) = rows (X * Yᵀ) := by
  simp only [rowsMul, rows, List.map_ofFn, Function.comp_def, dotZ_ofFn]
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  simp [Matrix.mul_apply]

/-- Entry `(i, j)` of a list of rows. -/
def ent (S : List (List ℤ)) (i j : ℕ) : ℤ := (S.getD i []).getD j 0

theorem ent_rows {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) :
    ent (rows X) i j = X i j := by
  simp [ent, rows, List.getD_eq_getElem?_getD]

theorem rowAbs_rows {m : ℕ} (X : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    (((rows X).getD i []).map abs).sum = ∑ j, |X i j| := by
  simp [rows, List.getD_eq_getElem?_getD, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- Symmetry and weak diagonal dominance of an `m × m` list of rows. -/
def ddOK (m : ℕ) (S : List (List ℤ)) : Bool :=
  decide (∀ i j : Fin m, ent S i j = ent S j i) &&
    decide (∀ i : Fin m, ((S.getD i []).map abs).sum ≤ 2 * ent S i i)

/-- The congruence certificate: `P` lower triangular with positive diagonal and `P Zᵀ Pᵀ`
symmetric and diagonally dominant. -/
def congOK {m : ℕ} (P Z : Matrix (Fin m) (Fin m) ℤ) : Bool :=
  decide (∀ i j : Fin m, i.val < j.val → ent (rows P) i j = 0) &&
    decide (∀ i : Fin m, 0 < ent (rows P) i i) &&
    ddOK m (rowsMul (rowsMul (rows P) (rows Z)) (rows P))

theorem offDiag_le {m : ℕ} (T : Matrix (Fin m) (Fin m) ℤ) (i : Fin m)
    (h : ∑ j, |T i j| ≤ 2 * T i i) :
    (∑ j, if i = j then (0 : ℝ) else |(T i j : ℝ)|) ≤ (T i i : ℝ) := by
  have h3 : (∑ j, if i = j then (0 : ℤ) else |T i j|) + |T i i| = ∑ j, |T i j| := by
    have he : ∑ j, |T i j| =
        ∑ j, ((if i = j then (0 : ℤ) else |T i j|) + if i = j then |T i j| else 0) :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [he, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have h4 : (∑ j, if i = j then (0 : ℤ) else |T i j|) ≤ T i i := by
    linarith [le_abs_self (T i i), neg_abs_le (T i i)]
  have h5 : ((∑ j, if i = j then (0 : ℤ) else |T i j| : ℤ) : ℝ) ≤ (T i i : ℝ) := by
    exact_mod_cast h4
  simpa [apply_ite (Int.cast : ℤ → ℝ)] using h5

theorem posSemidef_of_congOK {m : ℕ} {P Z : Matrix (Fin m) (Fin m) ℤ} (h : congOK P Z = true) :
    (Z.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  simp only [congOK, ddOK, Bool.and_eq_true, decide_eq_true_eq, rowsMul_rows, ent_rows,
    rowAbs_rows] at h
  obtain ⟨⟨htri, hpos⟩, hsym, hdd⟩ := h
  set T := P * Zᵀ * Pᵀ with hT
  let c : ℤ →+* ℝ := Int.castRingHom ℝ
  have hTr : (T.map c).PosSemidef := by
    refine Matrix.posSemidef_of_diagonallyDominant ?_ fun i => ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, c, hsym j i]
    · simpa [c] using offDiag_le T i (hdd i)
  set Pr := P.map c
  have hlow : Pr.IsLowerTriangular := fun i j hij => by
    have hij' : i < j := by simpa using hij
    simp [Pr, c, htri i j hij']
  have hne : Pr.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular Pr hlow]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simp only [Pr, c, Matrix.map_apply, Int.coe_castRingHom]
      exact_mod_cast (hpos i).ne'
  have hdet : IsUnit Pr.det := hne.isUnit
  have hdetT : IsUnit Prᵀ.det := by rwa [Matrix.det_transpose]
  have hmap : T.map c = Pr * (Z.map c)ᵀ * Prᵀ := by
    simp only [hT, Matrix.map_mul, Matrix.transpose_map, Pr]
  have hZ : (Z.map c)ᵀ = Pr⁻¹ * T.map c * (Pr⁻¹)ᴴ := by
    rw [hmap, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetT, Matrix.mul_one]
  have hZt : ((Z.map c)ᵀ).PosSemidef := hZ ▸ hTr.mul_mul_conjTranspose_same _
  simpa [c] using hZt.transpose

/-- **A packed matrix is positive semidefinite** in units `1 / q`, from its congruence
certificate `P`. -/
theorem psd_of_cong {m q : ℕ} {Z PL : List ℤ} (h : congOK (matOf m PL) (matOf m Z) = true) :
    (Matrix.of fun i j => (matOf m Z i j : ℝ) / q).PosSemidef := by
  have := (posSemidef_of_congOK h).smul (a := (q : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))
  convert this using 1
  ext i j
  simp [div_eq_inv_mul]

end D4Packing.CasePairs
