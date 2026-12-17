/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The definitions `offAbs`, `DomTest`, `symMat` and `BlockPD` are ported from
`D4Packing/Capture/CoeffTests.lean` and `D4Packing/Capture/SquareSums.lean` of M. Jaswal, "The
sphere packing problem in dimension 4" (2026), Lean package, doi:10.5281/zenodo.25255650,
copyright (c) 2026 Manvir Jaswal, released under the Apache License 2.0; they are token-identical
to the source (checked by script). The theorems are new.
-/

module

public import Mathlib.Analysis.Matrix.LDL
public import MathlibExt.Geometry.JaswalSlices.Decode
public import MathlibExt.LinearAlgebra.Matrix.UpperRowsPosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Jaswal's test of positive definiteness of a stored block, from positive definiteness

Jaswal's slice certificates (Proposition 5.7, fields `pole.lo`, `pole.hi`, `pole.top` of
`CertificateChecks`) state the positive definiteness of a stored block `B` of size `n` as
`BlockPD B n := DomTest (symMat B n)`: there is an integer lower-triangular `U` with nonzero
diagonal such that `U M Uᵀ` is strictly diagonally dominant. That is an existential statement, so
any proof of positive definiteness gives it:

* `domTest_of_posDef`: a rational matrix that is positive definite in `ℝ` passes `DomTest`. The
  witness is `U = ⌊N · L⌋` for `L` the inverse lower factor of the `LDLᵀ` decomposition
  (`LDL.lowerInv`) and `N` large: `U M Uᵀ / N² → L M Lᵀ`, which is diagonal with positive
  diagonal, and strict diagonal dominance is an open condition.
* `blockPD_of_posDef`: the same for a stored block, from the positive definiteness of the matrix
  `UpperRows.symMat` of its rows read as lists (the form of the generated theorems
  `<block>_posDef` of `JaswalSlices.{Lo,Hi,Top}PD` and `JaswalSlices.Large`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix Filter Topology

namespace MathlibExt.Geometry.JaswalSlices

/-- The off-diagonal absolute row sum. -/
def offAbs {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedRing R] (D : Matrix (ι) (ι) R)
    (i : ι) : R :=
  ∑ j, if j = i then 0 else |D i j|

/-- The test of positive definiteness of Section D.6: an integer lower-triangular matrix `U` with
nonzero diagonal for which `UMUᵗ` is strictly diagonally dominant with positive diagonal. -/
def DomTest {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, (∀ i j, i < j → U i j = 0) ∧ (∀ i, U i i ≠ 0) ∧
    ∀ i, offAbs (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i <
      (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i i

/-- A stored block as a rational symmetric matrix of size `n`. -/
def symMat (B : Array (Array Int)) (n : Nat) : Matrix (Fin n) (Fin n) ℚ :=
    fun i j => (symEntry B i j : ℚ)

/-- The test of positive definiteness of a stored block of size `n`. -/
def BlockPD (B : Array (Array Int)) (n : Nat) : Prop := DomTest (symMat B n)

/-! ### `DomTest` from positive definiteness -/

lemma offAbs_map_cast {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℚ) (i : ι) :
    offAbs (S.map (Rat.cast : ℚ → ℝ)) i = ((offAbs S i : ℚ) : ℝ) := by
  unfold offAbs; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma offAbs_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : 0 ≤ c)
    (S : Matrix ι ι ℝ) (i : ι) : offAbs (c • S) i = c * offAbs S i := by
  unfold offAbs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp
  · simp [abs_mul, abs_of_nonneg hc]

/-- `⌊N x⌋ / N → x`. -/
lemma tendsto_intFloor_mul_div (x : ℝ) :
    Tendsto (fun N : ℕ => ((⌊(N : ℝ) * x⌋ : ℤ) : ℝ) / N) atTop (𝓝 x) := by
  have h1 : Tendsto (fun N : ℕ => x - 1 / (N : ℝ)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hN']
    have := Int.lt_floor_add_one ((N : ℝ) * x)
    rw [sub_mul, div_mul_cancel₀ _ hN'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN', mul_comm]
    exact Int.floor_le _

/-- A rational matrix that is positive definite in `ℝ` passes Jaswal's `DomTest`. -/
theorem domTest_of_posDef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hM : (M.map (Rat.cast : ℚ → ℝ)).PosDef) : DomTest M := by
  set S : Matrix (Fin n) (Fin n) ℝ := M.map (Rat.cast : ℚ → ℝ) with hS
  set L : Matrix (Fin n) (Fin n) ℝ := LDL.lowerInv hM with hL
  have hLlow : ∀ i j, i < j → L i j = 0 := fun i j hij => LDL.isLowerTriangular_lowerInv hM hij
  have hD : L * S * Lᵀ = LDL.diag hM := by
    rw [LDL.diag_eq_lowerInv_conj, conjTranspose_eq_transpose_of_trivial]
  have hDpd : (L * S * Lᵀ).PosDef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    refine hM.mul_mul_conjTranspose_same ?_
    exact Matrix.vecMul_injective_of_isUnit (isUnit_of_invertible L)
  -- the limit matrix is diagonal with positive diagonal
  have hoff : ∀ i, offAbs (L * S * Lᵀ) i = 0 := by
    intro i
    unfold offAbs
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [hD, LDL.diag, diagonal_apply_ne _ (Ne.symm h), abs_zero]
  have hdiag : ∀ i, 0 < (L * S * Lᵀ) i i := fun i => hDpd.diag_pos
  have hLdiag : ∀ i, L i i ≠ 0 := by
    intro i
    have hdet := (Matrix.isUnit_det_of_invertible L).ne_zero
    rw [det_of_isLowerTriangular L (LDL.isLowerTriangular_lowerInv hM)] at hdet
    exact Finset.prod_ne_zero_iff.mp hdet i (mem_univ _)
  -- the scaled rounded matrices
  set A : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun N i j => ((⌊(N : ℝ) * L i j⌋ : ℤ) : ℝ) / N with hA
  have hAt : ∀ i j, Tendsto (fun N => A N i j) atTop (𝓝 (L i j)) :=
    fun i j => tendsto_intFloor_mul_div (L i j)
  have hTt : ∀ i j, Tendsto (fun N => (A N * S * (A N)ᵀ) i j) atTop
      (𝓝 ((L * S * Lᵀ) i j)) := by
    intro i j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    refine tendsto_finsetSum _ fun k _ => Tendsto.mul ?_ (hAt j k)
    exact tendsto_finsetSum _ fun l _ => (hAt i l).mul tendsto_const_nhds
  have hOt : ∀ i, Tendsto (fun N => offAbs (A N * S * (A N)ᵀ) i) atTop
      (𝓝 (offAbs (L * S * Lᵀ) i)) := by
    intro i
    unfold offAbs
    refine tendsto_finsetSum _ fun j _ => ?_
    split_ifs
    · exact tendsto_const_nhds
    · exact (hTt i j).abs
  have hev : ∀ᶠ N in atTop, 0 < N ∧ (∀ i, A N i i ≠ 0) ∧
      ∀ i, offAbs (A N * S * (A N)ᵀ) i < (A N * S * (A N)ᵀ) i i := by
    refine (eventually_gt_atTop 0).and (((eventually_all.2 fun i =>
      (hAt i i).eventually_ne (hLdiag i))).and (eventually_all.2 fun i => ?_))
    have h := (hOt i).sub (hTt i i)
    rw [hoff i, zero_sub] at h
    filter_upwards [h.eventually (gt_mem_nhds (neg_lt_zero.2 (hdiag i)))] with N hN
    linarith
  obtain ⟨N, hN0, hNd, hNdom⟩ := hev.exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨fun i j => ⌊(N : ℝ) * L i j⌋, fun i j hij => ?_, fun i hi => ?_, fun i => ?_⟩
  · simp [hLlow i j hij]
  · apply hNd i
    simp only [hA, hi, Int.cast_zero, zero_div]
  · set U : Matrix (Fin n) (Fin n) ℤ := fun i j => ⌊(N : ℝ) * L i j⌋ with hU
    have hUA : U.map (Int.cast : ℤ → ℝ) = (N : ℝ) • A N := by
      ext a b
      change ((⌊(N : ℝ) * L a b⌋ : ℤ) : ℝ) = (N : ℝ) * (((⌊(N : ℝ) * L a b⌋ : ℤ) : ℝ) / N)
      field_simp
    have hcast : (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ).map
        (Rat.cast : ℚ → ℝ) = ((N : ℝ) ^ 2) • (A N * S * (A N)ᵀ) := by
      have h1 : (U.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) =
          U.map (Int.cast : ℤ → ℝ) := by
        ext a b; simp
      have hm := Matrix.map_mul (L := U.map (Int.cast : ℤ → ℚ) * M)
        (M := (U.map (Int.cast : ℤ → ℚ))ᵀ) (f := (Rat.castHom ℝ))
      have hm2 := Matrix.map_mul (L := U.map (Int.cast : ℤ → ℚ)) (M := M) (f := (Rat.castHom ℝ))
      simp only [Rat.coe_castHom] at hm hm2
      rw [hm, hm2, Matrix.transpose_map, h1, hUA, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
    have key := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => (offAbs X i, X i i)) hcast
    simp only [Prod.mk.injEq] at key
    obtain ⟨ko, kd⟩ := key
    rw [offAbs_map_cast, offAbs_smul _ (sq_nonneg _)] at ko
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at kd
    have : ((offAbs (U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i : ℚ) : ℝ) <
        (((U.map (Int.cast : ℤ → ℚ) * M * (U.map (Int.cast : ℤ → ℚ))ᵀ) i i : ℚ) : ℝ) := by
      rw [ko, kd]
      exact mul_lt_mul_of_pos_left (hNdom i) (by positivity)
    exact_mod_cast this

/-! ### Stored blocks given as lists of rows -/

/-- The stored block whose rows are the lists `Q`. -/
def rowsArr (Q : List (List ℤ)) : Array (Array Int) := (Q.map List.toArray).toArray

lemma symEntry_rowsArr (Q : List (List ℤ)) (i j : ℕ) :
    symEntry (rowsArr Q) i j = MathlibExt.LinearAlgebra.UpperRows.symEntry Q i j := by
  unfold symEntry MathlibExt.LinearAlgebra.UpperRows.symEntry rowsArr
  split_ifs <;>
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map]

lemma symMat_rowsArr (Q : List (List ℤ)) (n : ℕ) :
    (symMat (rowsArr Q) n).map (Rat.cast : ℚ → ℝ) =
      (MathlibExt.LinearAlgebra.UpperRows.symMat Q n).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [symMat, MathlibExt.LinearAlgebra.UpperRows.symMat, symEntry_rowsArr]

/-- A stored block whose rows `Q` give a positive definite matrix in `ℝ` passes `BlockPD`. -/
theorem blockPD_of_posDef {Q : List (List ℤ)} {n : ℕ}
    (h : ((MathlibExt.LinearAlgebra.UpperRows.symMat Q n).map (Int.cast : ℤ → ℝ)).PosDef) :
    BlockPD (rowsArr Q) n :=
  domTest_of_posDef _ (by rw [symMat_rowsArr]; exact h)

end MathlibExt.Geometry.JaswalSlices
