/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAAssembly
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAStationary
public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.PackedDominance
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# `TestE` from a packed dominance certificate

The coordinates `Option Var` are numbered `0` (the constant), `1 + f` (`c′_f`), `67 + r` (`α_r`)
and `91 + p` (`X_{ij}`, `i < j`, in lexicographic order), the order of the deposit's checker. With
that numbering, `TestE P D` follows from the stationarity of `Bst` (`stat_eq`), the assembly lemma
`RG_yPoly`, and a passing packed check (`DDData.dom`) whose matrix is `symM (RM Bst P D)`.
-/

@[expose] public section

open Matrix

namespace SpherePackingDimensionFour.Capture

/-- The index of the pair `i < j` in lexicographic order. -/
def pairIdx (i j : ℕ) : ℕ := i * 23 - i * (i - 1) / 2 + j - i - 1

/-- The numbering of the coordinates. -/
def ixToNat : Ix → ℕ
  | none => 0
  | some (.inl f) => 1 + f
  | some (.inr (.inl r)) => 67 + r
  | some (.inr (.inr p)) => 91 + pairIdx p.1.1 p.1.2

lemma ixToNat_lt (x : Ix) : ixToNat x < 367 := by revert x; decide +kernel

/-- The numbering, into `Fin 367`. -/
def ixToFin (x : Ix) : Fin 367 := ⟨ixToNat x, ixToNat_lt x⟩

/-- The pair of index `p` among the pairs `(i, j)`, `i ≤ i₀ < j`, in lexicographic order. -/
def pairOf : ℕ → ℕ → ℕ → Ix
  | 0, _, _ => none
  | fuel + 1, i, p =>
    if h : i < 23 then
      if h2 : p < 23 - i then
        some (.inr (.inr ⟨(⟨i, by omega⟩, ⟨i + 1 + p, by omega⟩), by
          simp only [Fin.mk_lt_mk]; omega⟩))
      else pairOf fuel (i + 1) (p - (23 - i))
    else none

/-- The inverse numbering. -/
def ixOfNat (k : ℕ) : Ix :=
  if k = 0 then none
  else if h : k < 67 then some (.inl ⟨k - 1, by omega⟩)
  else if h : k < 91 then some (.inr (.inl ⟨k - 67, by omega⟩))
  else pairOf 24 0 (k - 91)

/-- The inverse numbering, on `Fin 367`. -/
def ixOfFin (k : Fin 367) : Ix := ixOfNat k

lemma ixOfFin_ixToFin : ∀ x, ixOfFin (ixToFin x) = x := by decide +kernel

lemma ixToFin_ixOfFin : ∀ k, ixToFin (ixOfFin k) = k := by decide +kernel

/-- The numbering as an equivalence. -/
def ixEquiv : Ix ≃ Fin 367 :=
  ⟨ixToFin, ixOfFin, ixOfFin_ixToFin, ixToFin_ixOfFin⟩

lemma offAbs_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℚ) (e : ι ≃ κ) (i : ι) :
    offAbs (M.submatrix e e) i = offAbs M (e i) := by
  unfold offAbs
  rw [← e.sum_comp]
  simp [e.injective.eq_iff]

/-- **`TestE` from a packed certificate.** If the packed matrix of `d`, renumbered by `e`, is the
symmetric matrix of `γ − t + ŝG − Q` with the substitution `Bst`, and the packed dominance check
passes, then `TestE P D` holds. -/
theorem testE_of_dd (P : RowPQ) (D : RowDataQ) (d : KPack.DDData) (e : Ix ≃ Fin d.n)
    (hA : symM (RM Bst P D) = d.Am.submatrix e e) (hg : d.globOK = true)
    (hc : ∀ k < d.n, d.colOK k = true) (hr : ∀ i < d.n, d.rowOK i = true) : TestE P D := by
  refine ⟨Bst, Est, Mst, stat_eq, symM (RM Bst P D), fun a b => ?_, ?_, d.Lm.submatrix e e,
    d.P, fun i => ?_⟩
  · simp only [symM, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, add_comm]
  · rw [RG_yPoly, ← qfL_symM]; rfl
  · have hL : ((d.Lm.submatrix e e).map (Int.cast : ℤ → ℚ) *
        ((d.Lm.submatrix e e).map (Int.cast : ℤ → ℚ))ᵀ) =
        (d.Lm.map (Int.cast : ℤ → ℚ) * (d.Lm.map (Int.cast : ℤ → ℚ))ᵀ).submatrix e e := by
      rw [← Matrix.submatrix_map, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    have hM : ∀ N : Matrix (Fin d.n) (Fin d.n) ℚ, d.Am.submatrix e e -
        (4 : ℚ) ^ (-(d.P : ℤ)) • N.submatrix e e =
          (d.Am - (4 : ℚ) ^ (-(d.P : ℤ)) • N).submatrix e e :=
      fun N => by ext; simp
    rw [hA, hL, hM, offAbs_submatrix, Matrix.submatrix_apply]
    exact d.dom hg hc hr (e i)

end SpherePackingDimensionFour.Capture
