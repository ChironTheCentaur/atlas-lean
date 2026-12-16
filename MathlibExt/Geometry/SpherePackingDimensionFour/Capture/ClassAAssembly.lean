/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassACheck
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

/-!
# The class A quadratic `γ − t + ŝG − Q` as a matrix (assembly lemma)

For every row `(P, D)` and every substitution `c = B c′`, `RG P D (yPoly B)` is the quadratic form
`zᵗ M z` of an explicit computable matrix `M = RM B P D` (`RG_yPoly`): the linear forms `F_n`, the
relations, the metric `G` and the terms of `Q` are sums of outer products of explicit coordinate
vectors. `TestE` then needs only the symmetric part `symM (RM B P D)` (`qfL_symM`).
-/

@[expose] public section

open Finset MvPolynomial Matrix

namespace SpherePackingDimensionFour.Capture

/-- The index set of the vector `z = (1, c′, α, X)`. -/
abbrev Ix := Option Var

/-- The linear polynomial `∑ₐ f(a) zₐ`. -/
noncomputable def linL : (Ix → ℚ) →ₗ[ℚ] MvPolynomial Var ℚ where
  toFun f := ∑ a, C (f a) * zP a
  map_add' f g := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul, RingHom.id_apply, mul_sum,
      mul_assoc]

/-- The quadratic polynomial `∑ₐ ∑_b M(a,b) zₐ z_b`. -/
noncomputable def qfL : Matrix Ix Ix ℚ →ₗ[ℚ] MvPolynomial Var ℚ where
  toFun M := ∑ a, ∑ b, C (M a b) * zP a * zP b
  map_add' M N := by simp only [Matrix.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, smul_eq_C_mul, RingHom.id_apply, mul_sum,
      mul_assoc]

lemma linL_apply (f : Ix → ℚ) : linL f = ∑ a, C (f a) * zP a := rfl

lemma qfL_apply (M : Matrix Ix Ix ℚ) : qfL M = ∑ a, ∑ b, C (M a b) * zP a * zP b := rfl

lemma qfL_vecMulVec (f g : Ix → ℚ) : qfL (vecMulVec f g) = linL f * linL g := by
  simp only [qfL_apply, linL_apply, vecMulVec_apply, sum_mul_sum, map_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

lemma qfL_transpose (M : Matrix Ix Ix ℚ) : qfL Mᵀ = qfL M := by
  simp only [qfL_apply, transpose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-- The vector of the constant coordinate. -/
def e0 : Ix → ℚ := Pi.single none 1

lemma linL_single (a : Ix) : linL (Pi.single a 1) = zP a := by
  simp [linL_apply, Pi.single_apply]

lemma linL_e0 : linL e0 = 1 := by rw [e0, linL_single]; rfl

lemma linL_smul_e0 (c : ℚ) : linL (c • e0) = algebraMap ℚ _ c := by
  rw [map_smul, linL_e0, smul_eq_C_mul, mul_one, algebraMap_eq]

/-- The coordinate vector of `c_{j,a} = ∑_f B_{(j,a),f} c′_f`. -/
def cV (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) (j : Fin 24) (a : Fin 3) : Ix → ℚ
  | some (.inl f) => B (j, a) f
  | _ => 0

/-- The coordinate vector of `α_r`. -/
def alV (r : Fin 24) : Ix → ℚ := Pi.single (some (.inr (.inl r))) 1

/-- The coordinate vector of `X_{ij}` (zero unless `i < j`). -/
def xV (i j : Fin 24) : Ix → ℚ :=
  if h : i < j then Pi.single (some (.inr (.inr ⟨(i, j), h⟩))) 1 else 0

/-- The point `y` with the coordinate vectors as coordinates. -/
def yL (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ) : YG (Ix → ℚ) := ⟨cV B, alV, xV⟩

variable (B : Matrix (Fin 24 × Fin 3) (Fin 66) ℚ)

lemma yPoly_c (j : Fin 24) (a : Fin 3) : (yPoly B).c j a = linL (cV B j a) := by
  simp [yPoly, linL_apply, cV, Fintype.sum_option, Fintype.sum_sum_type, zP]

lemma yPoly_al (r : Fin 24) : (yPoly B).al r = linL (alV r) := by
  simp [yPoly, alV, linL_single, zP]

lemma yPoly_X (i j : Fin 24) : (yPoly B).X i j = linL (xV i j) := by
  unfold xV; split_ifs with h <;> simp [yPoly, h, linL_single, zP]

lemma linL_algebraMap_mul (c : ℚ) (f : Ix → ℚ) :
    linL (algebraMap ℚ (Ix → ℚ) c * f) = algebraMap ℚ _ c * linL f := by
  have : algebraMap ℚ (Ix → ℚ) c * f = c • f := by ext; simp
  rw [this, map_smul, smul_eq_C_mul, algebraMap_eq]

lemma XvG_yPoly (i j : Fin 24) : XvG (yPoly B) i j = linL (XvG (yL B) i j) := by
  unfold XvG; split_ifs <;> simp [yPoly_al, yPoly_X, yL]

lemma utauG_yPoly (k j : Fin 24) : utauG (yPoly B) k j = linL (utauG (yL B) k j) := by
  simp [utauG, map_sum, linL_algebraMap_mul, yPoly_c, yL]

lemma TG_yPoly : TG (yPoly B) = linL (TG (yL B)) := by
  simp [TG, map_sum, yPoly_al, yL]

lemma pairSumG_yPoly : pairSumG (yPoly B) = linL (pairSumG (yL B)) := by
  simp only [pairSumG, map_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [map_add, linL_algebraMap_mul, yPoly_al, XvG_yPoly, yL]

lemma zvalG_yPoly (p : Fin 24 → Fin 24) (Z : Fin 24 → Fin 24 → ℚ) :
    zvalG (yPoly B) p Z = linL (zvalG (yL B) p Z) := by
  simp [zvalG, map_sum, linL_algebraMap_mul, XvG_yPoly]

/-- The coefficient vector of the form `F_n` at `y = (Bc′, α, X)`. -/
def fV (P : RowPQ) (n : FName) : Ix → ℚ :=
  match n with
  | .cap i j => (318 / 625 - 1 / 2 : ℚ) • e0 - utauG (yL B) i j - utauG (yL B) j i +
      (1 / 4 : ℚ) • alV i + (1 / 4 : ℚ) • alV j - XvG (yL B) i j
  | .defect j => P.defect_max • e0 - (1 / 2 : ℚ) • alV j - (1 / 2 : ℚ) • alV (partnerT j) -
      XvG (yL B) j (partnerT j)
  | .amax j => alV 0 - alV j
  | .sum i j => alV i + alV j + (2 : ℚ) • XvG (yL B) i j
  | .diff i j => alV i + alV j - (2 : ℚ) • XvG (yL B) i j
  | .one => e0
  | .a_hi => P.a_hi • e0 - alV 0
  | .a_lo => alV 0 - P.a_lo • e0
  | .t_lo => TG (yL B) - P.t_lo • e0
  | .t_hi => (P.rho ^ 2) • e0 - TG (yL B)
  | .t24 => (24 : ℚ) • alV 0 - TG (yL B)
  | .sigma => P.sigma_max • e0 - pairSumG (yL B)

lemma fvalG_yPoly (P : RowPQ) (n : FName) : fvalG P (yPoly B) n = linL (fV B P n) := by
  cases n <;>
    simp only [fvalG, fV, map_add, map_sub, map_smul, linL_e0, utauG_yPoly,
      XvG_yPoly, TG_yPoly, pairSumG_yPoly, yPoly_al, smul_eq_C_mul, algebraMap_eq, map_ofNat] <;>
    ring


/-- The matrix of a relation `link_{ij}`. -/
def linkM (i j : Fin 24) : Matrix Ix Ix ℚ :=
  if i = j then
    vecMulVec (alV i) e0 - (1 / 4 : ℚ) • vecMulVec (alV i) (alV i) -
      ∑ a, vecMulVec (cV B i a) (cV B i a)
  else
    vecMulVec (XvG (yL B) i j) e0 -
      (∑ a, ∑ b, ffQ i a j b • vecMulVec (cV B i a) (cV B j b)) +
      (1 / 2 : ℚ) • vecMulVec (alV j) (utauG (yL B) j i) +
      (1 / 2 : ℚ) • vecMulVec (alV i) (utauG (yL B) i j) -
      (uuQ i j / 4) • vecMulVec (alV i) (alV j)

/-- The matrix of the metric `G`. -/
def GM : Matrix Ix Ix ℚ :=
  vecMulVec e0 e0 + (∑ r, ∑ a, vecMulVec (cV B r a) (cV B r a)) +
    (∑ r, vecMulVec (alV r) (alV r)) +
    ∑ i, ∑ j, if i < j then vecMulVec (xV i j) (xV i j) else 0

/-- The matrix of `Q`. -/
def QdM (P : RowPQ) (D : RowDataQ) : Matrix Ix Ix ℚ :=
  (D.prods.map fun x => x.2.2 • vecMulVec (fV B P x.1) (fV B P x.2.1)).sum +
  (D.zs.map fun z => vecMulVec (fV B P z.1) (zvalG (yL B) z.2.1 z.2.2)).sum +
  (D.cs.map fun w => w.2.2 • (vecMulVec (alV w.1) (alV w.2.1) -
      vecMulVec (XvG (yL B) w.1 w.2.1) (XvG (yL B) w.1 w.2.1))).sum +
  (D.links.map fun l => l.2.2 • linkM B l.1 l.2.1).sum

/-- The (not necessarily symmetric) matrix of `γ − t + ŝG − Q`. -/
def RM (P : RowPQ) (D : RowDataQ) : Matrix Ix Ix ℚ :=
  P.gamma • vecMulVec e0 e0 - vecMulVec (TG (yL B)) e0 + P.s • GM B - QdM B P D

lemma qfL_ite (p : Prop) [Decidable p] (M : Matrix Ix Ix ℚ) :
    qfL (if p then M else 0) = if p then qfL M else 0 := by
  split_ifs <;> simp

lemma linkG_yPoly (i j : Fin 24) : linkG (yPoly B) i j = qfL (linkM B i j) := by
  unfold linkG linkM
  split_ifs with h
  · simp only [map_sub, map_smul, map_sum, qfL_vecMulVec, linL_e0, yPoly_al, yPoly_c,
      smul_eq_C_mul, algebraMap_eq]
    ring_nf
  · simp only [map_add, map_sub, map_smul, map_sum, qfL_vecMulVec, linL_e0, yPoly_al, yPoly_c,
      XvG_yPoly, utauG_yPoly, smul_eq_C_mul, algebraMap_eq]
    ring_nf

lemma GG_yPoly : GG (yPoly B) = qfL (GM B) := by
  unfold GG GM
  simp only [map_add, map_sum, qfL_ite, qfL_vecMulVec, linL_e0, yPoly_al, yPoly_c, yPoly_X, sq,
    mul_one]

lemma QdG_yPoly (P : RowPQ) (D : RowDataQ) : QdG P D (yPoly B) = qfL (QdM B P D) := by
  unfold QdG QdM
  simp only [map_add, map_list_sum, List.map_map, Function.comp_def, map_smul, map_sub,
    qfL_vecMulVec, fvalG_yPoly, zvalG_yPoly, yPoly_al, XvG_yPoly, linkG_yPoly, smul_eq_C_mul,
    algebraMap_eq, sq]

/-- **The assembly lemma.** For every row `(P, D)` and every substitution `B`,
`γ − t + ŝG − Q` at `y = (Bc′, α, X)` is the quadratic form `zᵗ (RM B P D) z`. -/
theorem RG_yPoly (P : RowPQ) (D : RowDataQ) : RG P D (yPoly B) = qfL (RM B P D) := by
  unfold RG RM
  simp only [map_add, map_sub, map_smul, qfL_vecMulVec, linL_e0, TG_yPoly, GG_yPoly, QdG_yPoly,
    smul_eq_C_mul, algebraMap_eq, mul_one]

/-- The symmetric part of a matrix. -/
def symM (M : Matrix Ix Ix ℚ) : Matrix Ix Ix ℚ := (1 / 2 : ℚ) • (M + Mᵀ)

lemma qfL_symM (M : Matrix Ix Ix ℚ) : qfL (symM M) = qfL M := by
  rw [symM, map_smul, map_add, qfL_transpose, smul_eq_C_mul, ← two_mul, ← mul_assoc, ← map_ofNat C,
    ← map_mul]
  norm_num

lemma qfL_eq_sum (M : Matrix Ix Ix ℚ) : qfL M = ∑ a, ∑ b, C (M a b) * zP a * zP b := rfl

end SpherePackingDimensionFour.Capture
