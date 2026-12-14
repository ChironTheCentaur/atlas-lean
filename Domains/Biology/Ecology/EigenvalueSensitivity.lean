/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Eigenvalue sensitivity and elasticity in matrix population models

This file proves Caswell's eigenvalue sensitivity formula (Caswell 1978; Magnus 1985, Theorem 2,
eq. (17)) and the elasticity sum identity (de Kroon et al. 1986; Jones 2023, §1.9).

## Main results

* `eigenvalue_sensitivity`: for a simple real eigenvalue `lam` of `A = Matrix.of a` with nonzero
  right eigenvector `w` and left eigenvector `v`, we have `v ⬝ᵥ w ≠ 0` and a locally defined root
  `Λ` of the characteristic polynomial, differentiable at `a` with `Λ a = lam` and
  `∂Λ/∂a_{ij} = v_i w_j / (v ⬝ᵥ w)`.
* `sum_elasticities`: for a nonnegative primitive matrix with positive eigenvectors `w, v` for
  `lam`, the elasticities `(a_{ij} / lam) * (v_i w_j / (v ⬝ᵥ w))` sum to `1`.
-/

@[expose] public section

namespace Domains.Biology.Ecology.EigenvalueSensitivity

open Matrix Polynomial Filter Topology Finset

variable {n : ℕ}

/-- **Jacobi's directional derivative of the determinant** at `t = 0`:
`d/dt|_{t=0} det(M + t H) = tr(adj(M) H)`. -/
private theorem hasDerivAt_det_add_smul (M H : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (M + t • H).det) (M.adjugate * H).trace 0 := by
  have hfun : (fun t : ℝ => (M + t • H).det) =
      fun t => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, (M (σ j) j + t * H (σ j) j) := by
    funext t
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, (M (σ j) j + t * H (σ j) j))
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ j : Fin n, (∏ k ∈ univ.erase j, (M (σ k) k + 0 * H (σ k) k)) * H (σ j) j) 0 := by
    refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul _ ?_
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := (univ : Finset (Fin n)))
      (f := fun j t => M (σ j) j + t * H (σ j) j) (f' := fun j => H (σ j) j) (x := (0 : ℝ))
      fun j _ => by
        have hlin : HasDerivAt (fun t : ℝ => t * H (σ j) j) (H (σ j) j) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (H (σ j) j)
        exact hlin.const_add (M (σ j) j)
  convert hsum using 1
  have hswap :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ j : Fin n, (∏ k ∈ univ.erase j, (M (σ k) k + 0 * H (σ k) k)) * H (σ j) j) =
      ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ k ∈ univ.erase j, M (σ k) k) * H (σ j) j) := by
    simp only [zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : (M.updateCol j (fun i => H i j)).det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ k ∈ univ.erase j, M (σ k) k) * H (σ j) j) := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ j), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      exact Matrix.updateCol_ne (ne_of_mem_erase hk)
    · exact Matrix.updateCol_self
  rw [← hcol, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

/-- If the `(i₀, i₀)` entry of `M.adjugate` is nonzero, then `ker M` is at most one-dimensional:
any nonzero `w ∈ ker M` has `w i₀ ≠ 0` and spans `ker M`. -/
private theorem ker_eq_span_of_adjugate_diag_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} {i₀ : Fin n}
    (hC : M.adjugate i₀ i₀ ≠ 0) {w x : Fin n → ℝ} (hw : w ≠ 0)
    (hMw : M *ᵥ w = 0) (hMx : M *ᵥ x = 0) :
    w i₀ ≠ 0 ∧ x = (x i₀ / w i₀) • w := by
  let M' : Matrix (Fin n) (Fin n) ℝ := M.updateRow i₀ (Pi.single i₀ (1 : ℝ))
  have hM'det : M'.det ≠ 0 := by
    change (M.updateRow i₀ (Pi.single i₀ (1 : ℝ))).det ≠ 0
    rwa [← Matrix.adjugate_apply]
  have hM'inj := Matrix.mulVec_injective_of_det_ne_zero hM'det
  have hM'ker : ∀ z : Fin n → ℝ, M *ᵥ z = 0 → M' *ᵥ z = z i₀ • Pi.single i₀ (1 : ℝ) := by
    intro z hMz
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp [M', Matrix.mulVec, dotProduct, Matrix.updateRow_self, Pi.single_apply]
    · have hrow : (M' *ᵥ z) i = (M *ᵥ z) i := by
        simp [M', Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi]
      rw [hrow, hMz]
      simp [hi]
  have hw0 : w i₀ ≠ 0 := by
    intro h0
    apply hw
    apply hM'inj
    rw [hM'ker w hMw, h0, zero_smul, Matrix.mulVec_zero]
  refine ⟨hw0, ?_⟩
  let y : Fin n → ℝ := w i₀ • x - x i₀ • w
  have hMy : M *ᵥ y = 0 := by
    simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hMx, hMw]
  have hy0 : y i₀ = 0 := by
    simp [y]
    ring
  have hy_eq : y = 0 := hM'inj (by rw [hM'ker y hMy, hy0, zero_smul, Matrix.mulVec_zero])
  ext j
  have hj := congrFun hy_eq j
  simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hj ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hw0]
  linarith

/-- **Caswell's eigenvalue sensitivity formula** (Caswell 1978; Magnus 1985, Theorem 2, eq. (17)).
Let `lam` be a simple real eigenvalue of `A = Matrix.of a` with nonzero right eigenvector `w` and
nonzero left eigenvector `v`. Then `v ⬝ᵥ w ≠ 0`, and there is a function `Λ` of the entries,
differentiable at `a` with `Λ a = lam`, which is a root of the characteristic polynomial near `a`
and satisfies `∂Λ/∂a_{ij} = v_i w_j / (v ⬝ᵥ w)`. -/
public theorem eigenvalue_sensitivity (a : Fin n → Fin n → ℝ) (lam : ℝ)
    (hsimple : (Matrix.of a).charpoly.rootMultiplicity lam = 1) (w v : Fin n → ℝ)
    (hw : w ≠ 0) (hv : v ≠ 0)
    (hAw : Matrix.of a *ᵥ w = lam • w) (hvA : v ᵥ* Matrix.of a = lam • v) :
    v ⬝ᵥ w ≠ 0 ∧
      ∃ Λ : (Fin n → Fin n → ℝ) → ℝ, Λ a = lam ∧ DifferentiableAt ℝ Λ a ∧
        (∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0) ∧
        ∀ i j, fderiv ℝ Λ a (Pi.single i (Pi.single j (1 : ℝ))) = v i * w j / (v ⬝ᵥ w) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of a
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.scalar (Fin n) lam - A
  let C : Matrix (Fin n) (Fin n) ℝ := M.adjugate
  have hsimpleA : A.charpoly.rootMultiplicity lam = 1 := hsimple
  have hchar_ne : A.charpoly ≠ 0 := fun h0 => by simp [h0] at hsimpleA
  have hroot : A.charpoly.IsRoot lam :=
    (Polynomial.rootMultiplicity_pos hchar_ne).mp (by omega)
  have hMdet : M.det = 0 := by
    rw [← Matrix.eval_charpoly A lam]
    exact hroot
  have hp'_ne : A.charpoly.derivative.eval lam ≠ 0 := by
    intro h0
    have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hchar_ne).mpr ⟨hroot, h0⟩
    omega
  have hshift_eq :
      ∀ t : ℝ, A.charpoly.eval (lam + t) = (M + t • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    intro t
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hderiv_poly : HasDerivAt (fun t : ℝ => A.charpoly.eval (lam + t))
      (A.charpoly.derivative.eval lam) 0 := by
    have h1 : HasDerivAt (fun x => A.charpoly.eval x)
        (A.charpoly.derivative.eval lam) (lam + 0) := by
      simpa only [add_zero] using A.charpoly.hasDerivAt lam
    have h2 : HasDerivAt (fun t : ℝ => lam + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add lam
    simpa only [Function.comp_def, mul_one] using h1.comp (0 : ℝ) h2
  have hderiv_det : HasDerivAt (fun t : ℝ => A.charpoly.eval (lam + t)) C.trace 0 := by
    simpa only [hshift_eq, mul_one] using hasDerivAt_det_add_smul M (1 : Matrix (Fin n) (Fin n) ℝ)
  have hp'_eq : A.charpoly.derivative.eval lam = C.trace :=
    hderiv_poly.unique hderiv_det
  have htr_ne : C.trace ≠ 0 := hp'_eq ▸ hp'_ne
  -- Step 2: Rank-one structure of `C = adj(lam I - A)` and `v ⬝ᵥ w ≠ 0`.
  obtain ⟨i₀, -, hC0⟩ : ∃ i₀ ∈ (univ : Finset (Fin n)), C i₀ i₀ ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero htr_ne
  have hMw : M *ᵥ w = 0 := by
    ext i
    have hi := congrFun hAw i
    simp only [M, A, Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith
  have hMTv : Mᵀ *ᵥ v = 0 := by
    rw [Matrix.mulVec_transpose]
    ext j
    have hj := congrFun hvA j
    simp only [M, A, Matrix.vecMul_sub, Matrix.scalar_apply, Matrix.vecMul_diagonal,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    linarith
  have hMC : ∀ i : Fin n, M *ᵥ (fun j => C j i) = 0 := by
    intro i
    ext k
    have hmul : (M * C) k i = 0 := by
      rw [Matrix.mul_adjugate, hMdet, zero_smul, Matrix.zero_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmul
  have hCM : Mᵀ *ᵥ (fun i => C i₀ i) = 0 := by
    rw [Matrix.mulVec_transpose]
    ext k
    have hmul : (C * M) i₀ k = 0 := by
      rw [Matrix.adjugate_mul, hMdet, zero_smul, Matrix.zero_apply]
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using hmul
  have hcol : ∀ i : Fin n, w i₀ ≠ 0 ∧ (fun j => C j i) = (C i₀ i / w i₀) • w := fun i =>
    ker_eq_span_of_adjugate_diag_ne_zero hC0 hw hMw (hMC i)
  have hC0T : Mᵀ.adjugate i₀ i₀ ≠ 0 := by
    rwa [← Matrix.adjugate_transpose, Matrix.transpose_apply]
  have hrow := ker_eq_span_of_adjugate_diag_ne_zero hC0T hv hMTv hCM
  have hw0 : w i₀ ≠ 0 := (hcol i₀).1
  have hv0 : v i₀ ≠ 0 := hrow.1
  let α : ℝ := C i₀ i₀ / (w i₀ * v i₀)
  have hC_rank1 : ∀ i j : Fin n, C j i = α * (v i * w j) := by
    intro i j
    have h1 : C j i = (C i₀ i / w i₀) * w j := congrFun (hcol i).2 j
    have h2 : C i₀ i = (C i₀ i₀ / v i₀) * v i := congrFun hrow.2 i
    rw [h1, h2]
    dsimp only [α]
    field_simp [hw0, hv0]
  have htr_dot : C.trace = α * (v ⬝ᵥ w) := by
    simp only [Matrix.trace, Matrix.diag, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hC_rank1 i i
  have hvw_ne : v ⬝ᵥ w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htr_dot
    exact htr_ne htr_dot
  have hC_formula : ∀ i j : Fin n, C j i = C.trace * (v i * w j / (v ⬝ᵥ w)) := by
    intro i j
    rw [hC_rank1 i j, htr_dot]
    field_simp [hvw_ne]
  -- Step 3: Apply the implicit function theorem to `F(b, μ) = (Matrix.of b).charpoly.eval μ`.
  let F : (Fin n → Fin n → ℝ) × ℝ → ℝ := fun p => (Matrix.of p.1).charpoly.eval p.2
  have hF_expr : F = fun p => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ j : Fin n, ((if σ j = j then p.2 else 0) - p.1 (σ j) j) := by
    funext p
    simp only [F, Matrix.eval_charpoly, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rfl
  have hcd : ContDiff ℝ 1 F := by
    rw [hF_expr]
    refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
    have hfactor : ∀ j : Fin n,
        ContDiff ℝ 1 (fun p : (Fin n → Fin n → ℝ) × ℝ =>
          (if σ j = j then p.2 else 0) - p.1 (σ j) j) := fun j => by
      have h1 : ContDiff ℝ 1 (fun p : (Fin n → Fin n → ℝ) × ℝ =>
          if σ j = j then p.2 else 0) := by
        by_cases hσ : σ j = j
        · simp only [hσ, ↓reduceIte]; exact contDiff_snd
        · simp only [hσ, ↓reduceIte]; exact contDiff_const
      have h2 : ContDiff ℝ 1 (fun p : (Fin n → Fin n → ℝ) × ℝ => p.1 (σ j) j) := by
        have ha : ContDiff ℝ 1 (fun M : Fin n → Fin n → ℝ => M (σ j)) :=
          contDiff_apply ℝ (fun _ : Fin n => Fin n → ℝ) (σ j)
        have hb : ContDiff ℝ 1 (fun f : Fin n → ℝ => f j) :=
          contDiff_apply ℝ (fun _ : Fin n => ℝ) j
        simpa only [Function.comp_def] using hb.comp (ha.comp contDiff_fst)
      exact h1.sub h2
    induction (univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact (hfactor j).mul ih
  have hF_fderiv : HasFDerivAt F (fderiv ℝ F (a, lam)) (a, lam) :=
    (hcd.differentiable one_ne_zero (a, lam)).hasFDerivAt
  let L₂ : ℝ →L[ℝ] ℝ :=
    fderiv ℝ F (a, lam) ∘L ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) ℝ
  have hL₂_one : L₂ 1 = C.trace := by
    have hpath : HasDerivAt (fun t : ℝ => ((a : Fin n → Fin n → ℝ), lam + t))
        (ContinuousLinearMap.inr ℝ (Fin n → Fin n → ℝ) ℝ 1) 0 :=
      (hasDerivAt_const (0 : ℝ) a).prodMk ((hasDerivAt_id (0 : ℝ)).const_add lam)
    have hF0 : HasFDerivAt F (fderiv ℝ F (a, lam)) (a, lam + 0) := by
      simpa only [add_zero] using hF_fderiv
    have hdet' : HasDerivAt (F ∘ fun t : ℝ => ((a : Fin n → Fin n → ℝ), lam + t)) C.trace 0 :=
      hderiv_det
    exact (hF0.comp_hasDerivAt 0 hpath).unique hdet'
  have hL₂_eq : L₂ = C.trace • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext_ring (by simp [hL₂_one])
  let g₂ : ℝ →L[ℝ] ℝ := C.trace⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hLg : L₂ ∘L g₂ = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext_ring (by simp [hL₂_eq, g₂, inv_mul_cancel₀ htr_ne])
  have hgL : g₂ ∘L L₂ = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext_ring (by simp [hL₂_eq, g₂, mul_inv_cancel₀ htr_ne])
  have hinv : L₂.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hLg hgL
  have hinv_eq : L₂.inverse = g₂ := ContinuousLinearMap.inverse_eq hLg hgL
  let Λ : (Fin n → Fin n → ℝ) → ℝ := hcd.contDiffAt.implicitFunction one_ne_zero hinv
  have hΛa : Λ a = lam := hcd.contDiffAt.implicitFunction_apply_self one_ne_zero hinv
  have hstrict := hcd.contDiffAt.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
  have hdiff : DifferentiableAt ℝ Λ a := hstrict.hasFDerivAt.differentiableAt
  have hev : ∀ᶠ b in 𝓝 a, (Matrix.of b).charpoly.eval (Λ b) = 0 := by
    filter_upwards [hcd.contDiffAt.eventually_apply_implicitFunction one_ne_zero hinv] with b hb
    change (Matrix.of b).charpoly.eval (Λ b) = A.charpoly.eval lam at hb
    rw [hb, hroot]
  refine ⟨hvw_ne, Λ, hΛa, hdiff, hev, fun i j => ?_⟩
  let E : Fin n → Fin n → ℝ := Pi.single i (Pi.single j (1 : ℝ))
  have hpathE : HasDerivAt (fun t : ℝ => (a + t • E, lam))
      (ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) ℝ E) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • E) E 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const E
    exact (h1.const_add a).prodMk (hasDerivAt_const (0 : ℝ) lam)
  have hFE0 : HasFDerivAt F (fderiv ℝ F (a, lam)) (a + (0 : ℝ) • E, lam) := by
    simpa only [zero_smul, add_zero] using hF_fderiv
  have hcompE : HasDerivAt (fun t : ℝ => F (a + t • E, lam))
      (fderiv ℝ F (a, lam) (ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) ℝ E)) 0 := by
    simpa only [Function.comp_def] using hFE0.comp_hasDerivAt 0 hpathE
  have hdetE_eq : ∀ t : ℝ, F (a + t • E, lam) = (M + t • (-Matrix.of E)).det := by
    intro t
    simp only [F, Matrix.eval_charpoly]
    congr 1
    ext r s
    simp [M, A]
    ring
  have hdetE : HasDerivAt (fun t : ℝ => F (a + t • E, lam)) (C * (-Matrix.of E)).trace 0 := by
    simpa only [hdetE_eq] using hasDerivAt_det_add_smul M (-Matrix.of E)
  have htrE : (C * (-Matrix.of E)).trace = -C j i := by
    rw [Matrix.mul_neg, Matrix.trace_neg]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, E, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [hli]
      · intro hi; exact absurd (mem_univ i) hi
    · intro k _ hkj
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hli : l = i
      · simp [hli, hkj]
      · simp [hli]
    · intro hj; exact absurd (mem_univ j) hj
  have hFE : fderiv ℝ F (a, lam) (ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) ℝ E) = -C j i :=
    (hcompE.unique hdetE).trans htrE
  have hfderivΛ : fderiv ℝ Λ a =
      -(L₂.inverse ∘L (fderiv ℝ F (a, lam) ∘L ContinuousLinearMap.inl ℝ (Fin n → Fin n → ℝ) ℝ)) :=
    hstrict.hasFDerivAt.fderiv
  change fderiv ℝ Λ a E = v i * w j / (v ⬝ᵥ w)
  rw [hfderivΛ]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, hFE, hinv_eq, g₂,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hC_formula i j]
  field_simp [htr_ne]

/-- **Elasticities sum to one** (de Kroon et al. 1986; Jones 2023, §1.9). For a nonnegative
primitive `n × n` matrix (`n ≥ 1`) with dominant eigenvalue `lam` and positive right and left
eigenvectors `w, v`, the elasticities `(a_{ij} / lam) * (v_i w_j / (v ⬝ᵥ w))` sum to `1`. -/
public theorem sum_elasticities (hn : 0 < n) (a : Fin n → Fin n → ℝ)
    (_ha : ∀ i j, 0 ≤ a i j) (hprim : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (Matrix.of a ^ k) i j)
    (lam : ℝ) (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hAw : Matrix.of a *ᵥ w = lam • w) (_hvA : v ᵥ* Matrix.of a = lam • v) :
    ∑ i, ∑ j, a i j / lam * (v i * w j / (v ⬝ᵥ w)) = 1 := by
  have hvw_pos : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ => mul_pos (hv i) (hw i)) ⟨⟨0, hn⟩, mem_univ _⟩
  have hpow : ∀ m : ℕ, (Matrix.of a ^ m) *ᵥ w = lam ^ m • w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  obtain ⟨k, hk_pos, hk_prim⟩ := hprim
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hpow0 : lam ^ k = 0 := zero_pow hk_pos.ne' |> fun h => h0.symm ▸ h
    have hpos : 0 < ((Matrix.of a ^ k) *ᵥ w) ⟨0, hn⟩ :=
      Finset.sum_pos (fun j _ => mul_pos (hk_prim ⟨0, hn⟩ j) (hw j)) ⟨⟨0, hn⟩, mem_univ _⟩
    rw [hpow k, hpow0, zero_smul, Pi.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  have hterm : ∀ i j : Fin n,
      a i j / lam * (v i * w j / (v ⬝ᵥ w)) =
        (v i * (a i j * w j)) * (lam * (v ⬝ᵥ w))⁻¹ := by
    intro i j
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hinner : ∀ i : Fin n, v i * ∑ j : Fin n, a i j * w j = lam * (v i * w i) := by
    intro i
    have hi := congrFun hAw i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  change (lam * (v ⬝ᵥ w)) * (lam * (v ⬝ᵥ w))⁻¹ = 1
  exact mul_inv_cancel₀ (mul_ne_zero hlam_ne hvw_pos.ne')

end Domains.Biology.Ecology.EigenvalueSensitivity
