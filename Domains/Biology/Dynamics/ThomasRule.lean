/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# Thomas' Rule and Gale–Nikaido Global Univalence (Soulé 2003)

Proves the Gale–Nikaido global univalence theorem for differentiable maps with P-matrix Jacobians
on Cartesian products of intervals, and uses it together with Brouwer's fixed-point theorem to
prove Soulé's (2003) Theorems 1′ and 1 (Thomas' rule: multistationarity requires a positive circuit
in the interaction graph, and in every signed row-permuted interaction graph `σ τ_I J(x)`).

## Main results

* `det_add_diagonal`: expansion of `det (A + diagonal d)` in terms of principal minors of `A`.
* `isPMatrix_sign_reversal`: Gale–Nikaido Lemma 1 — a P-matrix reverses no nonzero vector's signs.
* `isPMatrix_exists_pos_mulVec`: Gale–Nikaido Lemma 2 — a P-matrix maps some positive vector into
  the positive orthant.
* `gale_nikaido_injOn`: Gale–Nikaido global univalence for differentiable maps on products of
  intervals whose Jacobian is everywhere a P-matrix.
* `eq_of_principalMinors_nonneg`: Soulé (2003), Theorem 1′ — nonnegative principal minors of
  `-J(x)` force at most one nondegenerate zero.
* `exists_hasPositiveCircuit`: Soulé (2003), Theorem 1 (Thomas' rule) — two distinct nondegenerate
  zeros force a positive circuit in `σ τ_I J(x)` for some `x ∈ Ω`.

## References

* D. Gale, H. Nikaido, *The Jacobian matrix and global univalence of mappings*, Math. Ann. 159
  (1965), 81–93.
* C. Soulé, *Graphic requirements for multistationarity*, ComPlexUs 1 (2003), 123–133,
  Theorems 1 and 1′ (arXiv:q-bio/0403033).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Dynamics.ThomasRule

open Matrix Finset Set

variable {n : ℕ}

/-- `τ_I A`: negate every entry `A_{ij}` with `i ∈ I`. -/
def tauSign (I : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ I then -A i j else A i j

/-- `σ A`: permute rows of `A` by `(permRows σ A) i j = A (σ⁻¹ i) j`. -/
def permRows (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A (σ.symm i) j

/-- The interaction graph of `A` has a positive circuit on distinct vertices. -/
def HasPositiveCircuit (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (v : Fin (k + 1) → Fin n), Function.Injective v ∧
    0 < ∏ m, A (v (m + 1)) (v m)

/-- The Jacobian matrix `J(a)_{ij} = ∂F_i/∂x_j (a)` of `F : ℝ^n → ℝ^n` at `a`. -/
noncomputable def jacobian (F : (Fin n → ℝ) → Fin n → ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ F a (Pi.single j 1) i

/-- `a` is a nondegenerate zero of `F`: `F a = 0` and `det J(a) ≠ 0`. -/
def IsNondegenerateZero (F : (Fin n → ℝ) → Fin n → ℝ) (a : Fin n → ℝ) : Prop :=
  F a = 0 ∧ (jacobian F a).det ≠ 0

/-- A square real matrix is a **P-matrix** if every principal minor is strictly positive. -/
def IsPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∀ I : Finset ι,
    0 < (A.submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι))).det

/-! ## Section 1: Principal-minor expansion and P-matrix linear algebra -/

private lemma det_submatrix_reindex {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (f : κ ↪ ι) (I : Finset κ) :
    ((A.submatrix f f).submatrix (fun i : I => (i : κ)) (fun i : I => (i : κ))).det =
      (A.submatrix (fun i : (I.map f) => (i : ι)) (fun i : (I.map f) => (i : ι))).det := by
  let e : {x // x ∈ I} ≃ {y // y ∈ I.map f} :=
    { toFun := fun x => ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun x => by
        ext
        exact f.injective (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
      right_inv := fun y => by
        ext
        exact (Finset.mem_map.mp y.2).choose_spec.2 }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk]
  have hi := (Finset.mem_map.mp i.2).choose_spec.2
  have hj := (Finset.mem_map.mp j.2).choose_spec.2
  rw [hi, hj]

/-- Expansion of `det (A + diagonal d)` as a sum of diagonal products times principal minors. -/
theorem det_add_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (A + Matrix.diagonal d).det =
      ∑ T : Finset ι, (∏ i ∈ T, d i) *
        (A.submatrix (fun i : (Tᶜ : Finset ι) => (i : ι))
          (fun i : (Tᶜ : Finset ι) => (i : ι))).det := by
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm ι,
      ∏ i, (A + Matrix.diagonal d) (σ i) i =
        ∑ T : Finset ι, (∏ i ∈ T, if σ i = i then d i else 0) * (∏ i ∈ Tᶜ, A (σ i) i) := by
    intro σ
    have h1 : (∏ i : ι, (A + Matrix.diagonal d) (σ i) i) =
        ∏ i ∈ Finset.univ, ((if σ i = i then d i else 0) + A (σ i) i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with h
      · rw [h, add_comm]
      · rw [add_zero, zero_add]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  simp_rw [hprod, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  let P : Equiv.Perm ι → Prop := fun σ => ∀ i ∈ T, σ i = i
  have hzero : ∀ σ : Equiv.Perm ι, ¬ P σ →
      (Equiv.Perm.sign σ : ℝ) *
        ((∏ i ∈ T, if σ i = i then d i else 0) * ∏ i ∈ Tᶜ, A (σ i) i) = 0 := by
    intro σ hnot
    simp only [P, not_forall] at hnot
    obtain ⟨i, hiT, hne⟩ := hnot
    have hp : (∏ j ∈ T, if σ j = j then d j else 0) = 0 :=
      Finset.prod_eq_zero hiT (ite_eq_right_iff.mpr fun h => (hne h).elim)
    rw [hp, zero_mul, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := P) (fun σ _ hne => by
    by_contra hnot; exact hne (hzero σ hnot))]
  let mkTau : ∀ σ ∈ Finset.univ.filter P, Equiv.Perm {i // i ∈ (Tᶜ : Finset ι)} := fun σ hσ =>
    { toFun := fun x => ⟨σ x.1, by
        rw [Finset.mem_compl]
        intro hmem
        have hP : P σ := (Finset.mem_filter.mp hσ).2
        have hx := σ.injective (hP (σ x.1) hmem).symm
        exact (Finset.mem_compl.mp x.2) (hx ▸ hmem)⟩
      invFun := fun x => ⟨σ.symm x.1, by
        rw [Finset.mem_compl]
        intro hmem
        have hP : P σ := (Finset.mem_filter.mp hσ).2
        have := hP (σ.symm x.1) hmem
        rw [σ.apply_symm_apply] at this
        exact (Finset.mem_compl.mp x.2) (this ▸ hmem)⟩
      left_inv := fun x => by ext; exact σ.symm_apply_apply x.1
      right_inv := fun x => by ext; exact σ.apply_symm_apply x.1 }
  refine Finset.sum_bij' mkTau (fun τ _ => Equiv.Perm.ofSubtype τ)
    (fun _ _ => Finset.mem_univ _)
    (fun τ _ => by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hi))
    (fun σ hσ => by
      ext i
      by_cases hi : i ∈ Tᶜ
      · exact Equiv.Perm.ofSubtype_apply_of_mem _ hi
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]
        have hiT : i ∈ T := by simpa using hi
        exact ((Finset.mem_filter.mp hσ).2 i hiT).symm)
    (fun τ _ => by
      ext x
      exact Equiv.Perm.ofSubtype_apply_of_mem τ x.2)
    (fun σ hσ => by
      have hP : P σ := (Finset.mem_filter.mp hσ).2
      have hof : Equiv.Perm.ofSubtype (mkTau σ hσ) = σ := by
        ext i
        by_cases hi : i ∈ Tᶜ
        · exact Equiv.Perm.ofSubtype_apply_of_mem (mkTau σ hσ) hi
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (mkTau σ hσ) hi]
          exact (hP i (by simpa using hi)).symm
      have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign (mkTau σ hσ) := by
        calc Equiv.Perm.sign σ = Equiv.Perm.sign (Equiv.Perm.ofSubtype (mkTau σ hσ)) :=
              congrArg Equiv.Perm.sign hof.symm
          _ = Equiv.Perm.sign (mkTau σ hσ) := Equiv.Perm.sign_ofSubtype _
      have hd : (∏ i ∈ T, if σ i = i then d i else 0) = ∏ i ∈ T, d i :=
        Finset.prod_congr rfl fun i hi => ite_eq_left_iff.mpr fun h => (h (hP i hi)).elim
      have hA : (∏ i ∈ Tᶜ, A (σ i) i) =
          ∏ i : {i // i ∈ (Tᶜ : Finset ι)},
            (A.submatrix (fun i : (Tᶜ : Finset ι) => (i : ι))
              (fun i : (Tᶜ : Finset ι) => (i : ι))) (mkTau σ hσ i) i := by
        rw [← Finset.prod_coe_sort]
        rfl
      rw [hd, hA, hsign, Units.smul_def, zsmul_eq_mul]
      ring)

private lemma isPMatrix_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} (hA : IsPMatrix A) (f : κ ↪ ι) :
    IsPMatrix (A.submatrix f f) := by
  intro I
  rw [det_submatrix_reindex]
  exact hA (I.map f)

private lemma isPMatrix_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsPMatrix A) : IsPMatrix Aᵀ := by
  intro I
  have heq : (Aᵀ).submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι)) =
      (A.submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι)))ᵀ := rfl
  rw [heq, Matrix.det_transpose]
  exact hA I

private lemma isPMatrix_add_smul_one {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ I : Finset (Fin n),
      0 ≤ (M.submatrix (fun i : I => (i : Fin n)) (fun i : I => (i : Fin n))).det)
    {ε : ℝ} (hε : 0 < ε) : IsPMatrix (M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro I
  have heq : (M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
      (fun i : I => (i : Fin n)) (fun i : I => (i : Fin n)) =
      M.submatrix (fun i : I => (i : Fin n)) (fun i : I => (i : Fin n)) +
        Matrix.diagonal (fun _ : {i // i ∈ I} => ε) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : Fin n) ≠ (j : Fin n) := fun h => hij (Subtype.ext h)
      simp [hij, hne]
  rw [heq, det_add_diagonal]
  let f : {i // i ∈ I} ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hterm_nonneg : ∀ T : Finset {i // i ∈ I},
      0 ≤ (∏ _ ∈ T, ε) *
        ((M.submatrix f f).submatrix
          (fun i : (Tᶜ : Finset {i // i ∈ I}) => (i : {i // i ∈ I}))
          (fun i : (Tᶜ : Finset {i // i ∈ I}) => (i : {i // i ∈ I}))).det := by
    intro T
    rw [det_submatrix_reindex M f Tᶜ]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hε.le) (hM _)
  have huniv_pos : 0 < (∏ _ ∈ (Finset.univ : Finset {i // i ∈ I}), ε) *
      ((M.submatrix f f).submatrix
        (fun i : ((Finset.univ : Finset {i // i ∈ I})ᶜ : Finset {i // i ∈ I}) =>
          (i : {i // i ∈ I}))
        (fun i : ((Finset.univ : Finset {i // i ∈ I})ᶜ : Finset {i // i ∈ I}) =>
          (i : {i // i ∈ I}))).det := by
    have hempty : IsEmpty {i // i ∈ ((Finset.univ : Finset {i // i ∈ I})ᶜ : Finset _)} :=
      ⟨fun ⟨x, hx⟩ => by simp at hx⟩
    rw [Matrix.det_isEmpty, mul_one]
    exact Finset.prod_pos fun _ _ => hε
  exact lt_of_lt_of_le huniv_pos
    (Finset.single_le_sum (fun T _ => hterm_nonneg T) (Finset.mem_univ Finset.univ))

/-- **Gale–Nikaido Lemma 1 (sign-reversal property):** a P-matrix reverses no nonzero vector's
coordinate signs. -/
theorem isPMatrix_sign_reversal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsPMatrix A) {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ i, 0 < x i * (A *ᵥ x) i := by
  by_contra hall
  push Not at hall
  let I : Finset ι := Finset.univ.filter fun i => x i ≠ 0
  have hIne : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hx
    funext i
    by_contra hxi
    have : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    rw [hne] at this
    exact Finset.notMem_empty i this
  let f : {i // i ∈ I} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let AI : Matrix {i // i ∈ I} {i // i ∈ I} ℝ := A.submatrix f f
  let xI : {i // i ∈ I} → ℝ := fun i => x i.1
  let d : {i // i ∈ I} → ℝ := fun i => -(A *ᵥ x) i.1 / x i.1
  have hAIx : ∀ i : {i // i ∈ I}, (AI *ᵥ xI) i = (A *ᵥ x) i.1 := by
    intro i
    simp only [AI, xI, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, f,
      Function.Embedding.coeFn_mk]
    rw [Finset.sum_coe_sort I (fun j => A i.1 j * x j)]
    refine Finset.sum_subset (Finset.subset_univ I) fun j _ hj => ?_
    have hxj : x j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [hxj, mul_zero]
  have hd_nonneg : ∀ i : {i // i ∈ I}, 0 ≤ d i := by
    intro i
    have hxi : x i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
    have hle : x i.1 * (A *ᵥ x) i.1 ≤ 0 := hall i.1
    have hrew : d i = -(x i.1 * (A *ᵥ x) i.1) / (x i.1 ^ 2) := by
      simp only [d]; field_simp [hxi]
    rw [hrew]
    exact div_nonneg (neg_nonneg.mpr hle) (sq_nonneg _)
  have hker : (AI + Matrix.diagonal d) *ᵥ xI = 0 := by
    funext i
    have hxi : x i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
    simp only [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, hAIx i, Pi.zero_apply, d]
    field_simp [hxi]
    ring
  have hxI_ne : xI ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hIne
    intro h0
    have := congrFun h0 ⟨i₀, hi₀⟩
    exact (Finset.mem_filter.mp hi₀).2 this
  have hdet0 : (AI + Matrix.diagonal d).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨xI, hxI_ne, hker⟩
  have hAI_P : IsPMatrix AI := isPMatrix_submatrix hA f
  have hdet_pos : 0 < (AI + Matrix.diagonal d).det := by
    rw [det_add_diagonal]
    have hnn : ∀ T : Finset {i // i ∈ I},
        0 ≤ (∏ i ∈ T, d i) *
          (AI.submatrix (fun i : (Tᶜ : Finset _) => (i : {i // i ∈ I}))
            (fun i : (Tᶜ : Finset _) => (i : {i // i ∈ I}))).det := fun T =>
      mul_nonneg (Finset.prod_nonneg fun i _ => hd_nonneg i) (hAI_P Tᶜ).le
    have h0 : 0 < (∏ i ∈ (∅ : Finset {i // i ∈ I}), d i) *
        (AI.submatrix
          (fun i : ((∅ : Finset {i // i ∈ I})ᶜ : Finset _) => (i : {i // i ∈ I}))
          (fun i : ((∅ : Finset {i // i ∈ I})ᶜ : Finset _) => (i : {i // i ∈ I}))).det := by
      rw [Finset.prod_empty, one_mul]
      exact hAI_P _
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun T _ => hnn T) (Finset.mem_univ ∅))
  linarith

/-- **Gale–Nikaido Lemma 2:** every P-matrix maps some strictly positive vector into the strictly
positive orthant. -/
theorem isPMatrix_exists_pos_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsPMatrix A) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < (A *ᵥ v) i) := by
  by_cases hempty : IsEmpty ι
  · exact ⟨0, fun i => (hempty.false i).elim, fun i => (hempty.false i).elim⟩
  have : Nonempty ι := not_isEmpty_iff.mp hempty
  have hweak : ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, 0 < (A *ᵥ v) i) := by
    by_contra hnone
    let s : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioi (0 : ℝ)
    let t : Set (ι → ℝ) := {y | ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ y = A *ᵥ v}
    have hs_conv : Convex ℝ s := convex_pi fun _ _ => convex_Ioi 0
    have hs_open : IsOpen s := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
    have ht_conv : Convex ℝ t := by
      rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb _
      refine ⟨a • v₁ + b • v₂, fun i => add_nonneg (mul_nonneg ha (hv₁ i)) (mul_nonneg hb (hv₂ i)),
        ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hdisj : Disjoint s t := by
      rw [Set.disjoint_left]
      rintro y hy ⟨v, hv, rfl⟩
      exact hnone ⟨v, hv, fun i => hy i (Set.mem_univ i)⟩
    obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
    have hu_le : u ≤ 0 := by
      have h0t : (0 : ι → ℝ) ∈ t := ⟨0, fun _ => le_rfl, (Matrix.mulVec_zero A).symm⟩
      simpa using hft 0 h0t
    have hu_ge : 0 ≤ u := by
      by_contra hlt
      push Not at hlt
      let ones : ι → ℝ := fun _ => 1
      let ε : ℝ := (-u) / (|f ones| + 1)
      have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
      have hmem : (ε • ones) ∈ s := fun i _ => by simpa [ones] using hε
      have hlt' := hfs (ε • ones) hmem
      rw [map_smul, smul_eq_mul] at hlt'
      have hbound : -(ε * |f ones|) ≤ ε * f ones := by
        have := neg_abs_le (f ones); nlinarith
      have hfrac : ε * |f ones| < -u := by
        have hpos : 0 < |f ones| + 1 := by positivity
        have h1 : ε * (|f ones| + 1) = -u := div_mul_cancel₀ (-u) hpos.ne'
        nlinarith
      linarith
    have hu0 : u = 0 := le_antisymm hu_le hu_ge
    subst hu0
    let p : ι → ℝ := fun i => -f (Pi.single i 1)
    have hf_eq : ∀ x : ι → ℝ, f x = -(p ⬝ᵥ x) := by
      intro x
      have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [dotProduct, p, mul_comm]
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1s : (fun _ : ι => (1 : ℝ)) ∈ s := fun _ _ => zero_lt_one
      have := hfs _ h1s
      rw [hf_eq, h0, zero_dotProduct, neg_zero] at this
      exact lt_irrefl 0 this
    have hp_nonneg : ∀ i, 0 ≤ p i := by
      intro i
      by_contra hlt
      push Not at hlt
      let S : ℝ := ∑ j, |p j| + 1
      let ε : ℝ := (-p i) / (2 * S)
      have hS : 0 < S :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
      have hε : 0 < ε := div_pos (neg_pos.mpr hlt) (by positivity)
      let a : ι → ℝ := Pi.single i 1 + fun _ => ε
      have ha : a ∈ s := by
        intro j _
        simp only [Set.mem_Ioi, a, Pi.add_apply, Pi.single_apply]
        split_ifs <;> linarith
      have hfa := hfs a ha
      rw [hf_eq] at hfa
      have hdot : p ⬝ᵥ a = p i + ε * ∑ j, p j := by
        simp [dotProduct, a, Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, mul_comm]
      have hsum_le : ∑ j, p j ≤ S := by
        have h1 : ∑ j, p j ≤ ∑ j, |p j| := Finset.sum_le_sum fun j _ => le_abs_self (p j)
        linarith
      have hmul : ε * ∑ j, p j ≤ (-p i) / 2 := by
        have h1 : ε * ∑ j, p j ≤ ε * S := mul_le_mul_of_nonneg_left hsum_le hε.le
        have h2 : ε * S = (-p i) / 2 := by simp only [ε]; field_simp [hS.ne']
        linarith
      linarith
    have hATp_nonpos : ∀ j, (Aᵀ *ᵥ p) j ≤ 0 := by
      intro j
      have hmem : A *ᵥ Pi.single j (1 : ℝ) ∈ t :=
        ⟨Pi.single j 1, fun i => by simp [Pi.single_apply]; split_ifs <;> norm_num, rfl⟩
      have hge := hft _ hmem
      rw [hf_eq] at hge
      have hdot : p ⬝ᵥ (A *ᵥ Pi.single j 1) = (Aᵀ *ᵥ p) j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
      linarith
    obtain ⟨j, hj⟩ := isPMatrix_sign_reversal (isPMatrix_transpose hA) hp_ne
    have := mul_nonpos_of_nonneg_of_nonpos (hp_nonneg j) (hATp_nonpos j)
    linarith
  obtain ⟨v, hv0, hAv⟩ := hweak
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => (A *ᵥ v) i)
    Finset.univ_nonempty
  set m : ℝ := (A *ᵥ v) i₀
  have hm : 0 < m := hAv i₀
  set M : ℝ := ∑ i, ∑ j, |A i j| + 1
  have hM : 0 < M :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  set δ : ℝ := m / (2 * M)
  have hδ : 0 < δ := div_pos hm (by positivity)
  refine ⟨fun i => v i + δ, fun i => add_pos_of_nonneg_of_pos (hv0 i) hδ, fun i => ?_⟩
  have h1 : (A *ᵥ (fun j => v j + δ)) i = (A *ᵥ v) i + δ * ∑ j, A i j := by
    simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : |∑ j, A i j| ≤ M := by
    calc |∑ j, A i j| ≤ ∑ j, |A i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, ∑ j, |A k j| :=
        Finset.single_le_sum (f := fun k => ∑ j, |A k j|)
          (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ M := by linarith
  have h3 : -(δ * M) ≤ δ * ∑ j, A i j := by
    have := neg_abs_le (∑ j, A i j)
    nlinarith
  have h4 : δ * M = m / 2 := by simp only [δ]; field_simp [hM.ne']
  have h5 : m ≤ (A *ᵥ v) i := hi₀_min i (Finset.mem_univ i)
  linarith

/-! ## Section 2: Gale–Nikaido global univalence for differentiable maps -/

private lemma fderiv_eq_jacobian_mulVec {F : (Fin n → ℝ) → Fin n → ℝ} {a : Fin n → ℝ}
    (v : Fin n → ℝ) : fderiv ℝ F a v = jacobian F a *ᵥ v := by
  have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply, ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, jacobian, mul_comm]

private lemma gale_nikaido_le_eq : ∀ {m : ℕ} {a b : Fin m → ℝ}
    (_hab : ∀ i, a i ≤ b i) {G : (Fin m → ℝ) → Fin m → ℝ}
    (_hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ G x)
    (_hP : ∀ x ∈ Set.Icc a b, IsPMatrix (jacobian G x))
    (_hG : ∀ i, G b i ≤ G a i), b = a
  | 0, a, b, _, _, _, _, _ => Subsingleton.elim b a
  | m + 1, a, b, hab, G, hdiff, hP, hG => by
    -- Helper: if `x ∈ Icc a b` agrees with `a` at some coordinate and `G x ≤ G a`, then `x = a`.
    have hface : ∀ x ∈ Set.Icc a b, (∃ k : Fin (m + 1), x k = a k) →
        (∀ i, G x i ≤ G a i) → x = a := by
      intro x hx ⟨k, hxk⟩ hGx
      let ins : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u => k.insertNth (a k) u
      let G' : (Fin m → ℝ) → (Fin m → ℝ) := fun u => (G (ins u)) ∘ k.succAbove
      let a' : Fin m → ℝ := a ∘ k.succAbove
      let x' : Fin m → ℝ := x ∘ k.succAbove
      have hax' : ∀ i, a' i ≤ x' i := fun i => hx.1 (k.succAbove i)
      have hins_mem : ∀ u ∈ Set.Icc a' x', ins u ∈ Set.Icc a b := by
        intro u hu
        refine ⟨fun j => ?_, fun j => ?_⟩
        · refine Fin.succAboveCases (α := fun j => a j ≤ ins u j) k ?_ ?_ j
          · simp [ins]
          · intro i; simpa [ins, a'] using hu.1 i
        · refine Fin.succAboveCases (α := fun j => ins u j ≤ b j) k ?_ ?_ j
          · simpa [ins] using hab k
          · intro i
            simp only [ins, Fin.insertNth_apply_succAbove]
            exact (hu.2 i).trans (hx.2 (k.succAbove i))
      let ins0 : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun u => k.insertNth (0 : ℝ) u
      let insL : (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := ins0
            map_add' := fun u v => by
              funext j
              refine Fin.succAboveCases (α := fun j => ins0 (u + v) j = (ins0 u + ins0 v) j) k
                ?_ ?_ j
              · simp [ins0]
              · intro i; simp [ins0]
            map_smul' := fun c u => by
              funext j
              refine Fin.succAboveCases (α := fun j => ins0 (c • u) j = (c • ins0 u) j) k
                ?_ ?_ j
              · simp [ins0]
              · intro i; simp [ins0] }
      let projL : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun y => y ∘ k.succAbove
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      have hins_eq : ∀ u, ins u = insL u + Pi.single k (a k) := by
        intro u; funext j
        refine Fin.succAboveCases (α := fun j =>
          ins u j = ((insL u + Pi.single k (a k) : Fin (m + 1) → ℝ) j)) k ?_ ?_ j
        · simp [ins, insL, ins0]
        · intro i; simp [ins, insL, ins0, Fin.succAbove_ne]
      have hG'_fderiv : ∀ u ∈ Set.Icc a' x',
          HasFDerivAt G' (projL.comp ((fderiv ℝ G (ins u)).comp insL)) u := by
        intro u hu
        have h1 : HasFDerivAt ins insL u := by
          have h0 : HasFDerivAt (fun u => insL u + Pi.single k (a k)) insL u := by
            simpa using insL.hasFDerivAt.add (hasFDerivAt_const (Pi.single k (a k)) u)
          exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall hins_eq)
        have h2 : HasFDerivAt (fun u => G (ins u)) ((fderiv ℝ G (ins u)).comp insL) u :=
          (hdiff (ins u) (hins_mem u hu)).hasFDerivAt.comp u h1
        exact projL.hasFDerivAt.comp u h2
      have hG'_jac : ∀ u ∈ Set.Icc a' x',
          jacobian G' u = (jacobian G (ins u)).submatrix k.succAbove k.succAbove := by
        intro u hu
        ext i j
        simp only [jacobian, Matrix.submatrix_apply, (hG'_fderiv u hu).fderiv,
          ContinuousLinearMap.comp_apply, projL, insL, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
        have hsing : ins0 (Pi.single j (1 : ℝ)) = Pi.single (k.succAbove j) (1 : ℝ) := by
          funext l
          refine Fin.succAboveCases (α := fun l => ins0 (Pi.single j (1 : ℝ)) l =
            (Pi.single (k.succAbove j) (1 : ℝ) : Fin (m + 1) → ℝ) l) k ?_ ?_ l
          · simp [ins0, (Fin.succAbove_ne k j).symm]
          · intro r
            simp only [ins0, Fin.insertNth_apply_succAbove, Pi.single_apply]
            have : k.succAbove r = k.succAbove j ↔ r = j := (Fin.succAbove_right_injective).eq_iff
            simp [this]
        rw [hsing]
      have hins_a : ins a' = a := by
        funext j
        refine Fin.succAboveCases (α := fun j => ins a' j = a j) k ?_ ?_ j
        · simp [ins]
        · intro i; simp [ins, a']
      have hins_x : ins x' = x := by
        funext j
        refine Fin.succAboveCases (α := fun j => ins x' j = x j) k ?_ ?_ j
        · simp [ins, hxk]
        · intro i; simp [ins, x']
      have hx'_eq : x' = a' :=
        gale_nikaido_le_eq hax'
          (fun u hu => (hG'_fderiv u hu).differentiableAt)
          (fun u hu => by
            rw [hG'_jac u hu]
            exact isPMatrix_submatrix (hP (ins u) (hins_mem u hu))
              ⟨k.succAbove, Fin.succAbove_right_injective⟩)
          (fun i => by simp only [G', Function.comp_apply, hins_x, hins_a]; exact hGx _)
      funext j
      refine Fin.succAboveCases (α := fun j => x j = a j) k ?_ ?_ j
      · exact hxk
      · intro i; exact congrFun hx'_eq i
    by_contra hba
    -- Step A: positive separation near `a`.
    let K1 : Set (Fin (m + 1) → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ‖v‖ = 1}
    have hK1_compact : IsCompact K1 := by
      have hsub : K1 ⊆ Metric.sphere (0 : Fin (m + 1) → ℝ) 1 := fun v hv => by
        simpa [Metric.mem_sphere, dist_zero_right] using hv.2
      have hclosed : IsClosed K1 := by
        have h1 : IsClosed {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i} := by
          have : {v : Fin (m + 1) → ℝ | ∀ i, 0 ≤ v i} =
              ⋂ i : Fin (m + 1), {v | 0 ≤ v i} := by ext v; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {v : Fin (m + 1) → ℝ | ‖v‖ = 1} :=
          isClosed_eq continuous_norm continuous_const
        exact h1.inter h2
      exact (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).of_isClosed_subset hclosed hsub
    have hK1_ne : K1.Nonempty := by
      refine ⟨Pi.single 0 1, fun i => ?_, ?_⟩
      · simp [Pi.single_apply]; split_ifs <;> norm_num
      · simp [Pi.norm_single]
    let φ : (Fin (m + 1) → ℝ) → ℝ :=
      fun v => Finset.univ.sup' Finset.univ_nonempty fun i => (jacobian G a *ᵥ v) i
    have hφ_cont : Continuous φ := by
      have hlin : ∀ i : Fin (m + 1), Continuous fun v : Fin (m + 1) → ℝ => (jacobian G a *ᵥ v) i :=
        fun i => by
          simp only [Matrix.mulVec, dotProduct]
          fun_prop
      have hsup : ∀ (s : Finset (Fin (m + 1))) (hs : s.Nonempty),
          Continuous fun v : Fin (m + 1) → ℝ => s.sup' hs fun i => (jacobian G a *ᵥ v) i := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | @insert i s hi ih =>
          intro hs
          rcases s.eq_empty_or_nonempty with rfl | hne
          · simpa using hlin i
          · have heq : (fun v : Fin (m + 1) → ℝ =>
                (insert i s).sup' hs fun j => (jacobian G a *ᵥ v) j) =
                fun v => max ((jacobian G a *ᵥ v) i)
                  (s.sup' hne fun j => (jacobian G a *ᵥ v) j) := by
              funext v; exact Finset.sup'_insert hne _
            rw [heq]
            exact (hlin i).max (ih hne)
      exact hsup Finset.univ Finset.univ_nonempty
    obtain ⟨v₀, hv₀K, hv₀_min⟩ := hK1_compact.exists_isMinOn hK1_ne hφ_cont.continuousOn
    set c : ℝ := φ v₀
    have hc_pos : 0 < c := by
      have hv₀_ne : v₀ ≠ 0 := fun h0 => by
        have := hv₀K.2; rw [h0, norm_zero] at this; norm_num at this
      have ha_mem : a ∈ Set.Icc a b := ⟨fun _ => le_rfl, hab⟩
      obtain ⟨i, hi⟩ := isPMatrix_sign_reversal (hP a ha_mem) hv₀_ne
      have hJv : 0 < (jacobian G a *ᵥ v₀) i := by
        have hvi : 0 ≤ v₀ i := hv₀K.1 i
        rcases eq_or_lt_of_le hvi with h0 | hpos
        · rw [← h0, zero_mul] at hi; exact (lt_irrefl 0 hi).elim
        · exact pos_of_mul_pos_right hi hpos.le
      exact lt_of_lt_of_le hJv (Finset.le_sup' (f := fun j => (jacobian G a *ᵥ v₀) j)
        (Finset.mem_univ i))
    have hlin_lb : ∀ h : Fin (m + 1) → ℝ, (∀ i, 0 ≤ h i) →
        ∃ i, c * ‖h‖ ≤ (jacobian G a *ᵥ h) i := by
      intro h hh
      by_cases h0 : h = 0
      · subst h0; exact ⟨0, by simp⟩
      have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr h0
      let u : Fin (m + 1) → ℝ := ‖h‖⁻¹ • h
      have huK : u ∈ K1 := ⟨fun i => mul_nonneg (inv_nonneg.mpr hnorm.le) (hh i), by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']⟩
      have hcu : c ≤ φ u := hv₀_min huK
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i => (jacobian G a *ᵥ u) i)
      refine ⟨i, ?_⟩
      have hmul : (jacobian G a *ᵥ h) i = ‖h‖ * (jacobian G a *ᵥ u) i := by
        simp only [u, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hnorm.ne', one_mul]
      rw [hmul, ← hi]
      nlinarith
    have ha_mem : a ∈ Set.Icc a b := ⟨fun _ => le_rfl, hab⟩
    have ho := (hdiff a ha_mem).hasFDerivAt.isLittleO.bound (half_pos hc_pos)
    rw [Metric.eventually_nhds_iff] at ho
    obtain ⟨δ, hδ_pos, hδ⟩ := ho
    have hsep : ∀ x ∈ Set.Icc a b, x ≠ a → (∀ i, G x i ≤ G a i) → δ ≤ ‖x - a‖ := by
      intro x hx hxa hGx
      by_contra hlt
      push Not at hlt
      have hdist : dist x a < δ := by rwa [dist_eq_norm]
      have hbd := hδ hdist
      simp only [fderiv_eq_jacobian_mulVec] at hbd
      obtain ⟨i, hi⟩ := hlin_lb (x - a) (fun j => sub_nonneg.mpr (hx.1 j))
      have hcoord : |G x i - G a i - (jacobian G a *ᵥ (x - a)) i| ≤ c / 2 * ‖x - a‖ := by
        have h1 : ‖(G x - G a - jacobian G a *ᵥ (x - a)) i‖ ≤
            ‖G x - G a - jacobian G a *ᵥ (x - a)‖ := norm_le_pi_norm _ i
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using h1.trans hbd
      have hnorm_pos : 0 < ‖x - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
      have hgi : G x i ≤ G a i := hGx i
      have := (abs_le.mp hcoord).1
      nlinarith
    -- Step B: compact nonempty `S = {x ∈ [a, b] | δ ≤ ‖x - a‖ ∧ G x ≤ G a}`.
    let S : Set (Fin (m + 1) → ℝ) := {x | x ∈ Set.Icc a b ∧ δ ≤ ‖x - a‖ ∧ ∀ i, G x i ≤ G a i}
    have hG_cont : ContinuousOn G (Set.Icc a b) := fun x hx =>
      (hdiff x hx).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S := by
      have hIcc : IsClosed (Set.Icc a b) := isClosed_Icc
      have h1 : IsClosed {x : Fin (m + 1) → ℝ | δ ≤ ‖x - a‖} :=
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      have h2 : IsClosed {x ∈ Set.Icc a b | ∀ i, G x i ≤ G a i} := by
        have : {x ∈ Set.Icc a b | ∀ i, G x i ≤ G a i} =
            ⋂ i : Fin (m + 1), {x ∈ Set.Icc a b | G x i ≤ G a i} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun ⟨h1, h2⟩ i => ⟨h1, h2 i⟩, fun h => ⟨(h 0).1, fun i => (h i).2⟩⟩
        rw [this]
        refine isClosed_iInter fun i => ?_
        exact hG_cont.preimage_isClosed_of_isClosed hIcc
          (isClosed_le (continuous_apply i) continuous_const)
      have hSeq : S = {x ∈ Set.Icc a b | ∀ i, G x i ≤ G a i} ∩ {x | δ ≤ ‖x - a‖} := by
        ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
      rw [hSeq]
      exact h2.inter h1
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed fun _ hx => hx.1
    have hS_ne : S.Nonempty := ⟨b, ⟨hab, fun _ => le_rfl⟩, hsep b ⟨hab, fun _ => le_rfl⟩ hba hG, hG⟩
    obtain ⟨xstar, hxstarS, hxstar_min⟩ := hS_compact.exists_isMinOn hS_ne
      (by fun_prop : Continuous fun x : Fin (m + 1) → ℝ => ∑ i, x i).continuousOn
    -- Step C: `a < xstar` strictly in every coordinate, then perturb by `-t • v`.
    have hxstar_ne : xstar ≠ a := by
      intro h0
      have := hxstarS.2.1; rw [h0, sub_self, norm_zero] at this; linarith
    have hxstar_gt : ∀ i, a i < xstar i := by
      intro i
      rcases eq_or_lt_of_le (hxstarS.1.1 i) with heq | hlt
      · exact (hxstar_ne (hface xstar hxstarS.1 ⟨i, heq.symm⟩ hxstarS.2.2)).elim
      · exact hlt
    obtain ⟨v, hv_pos, hJv_pos⟩ := isPMatrix_exists_pos_mulVec (hP xstar hxstarS.1)
    have hderiv_at : ∀ i,
        HasDerivAt (fun t : ℝ => G (xstar - t • v) i) (-(jacobian G xstar *ᵥ v) i) 0 := by
      intro i
      have hline : HasDerivAt (fun t : ℝ => xstar - t • v) (-v) (0 : ℝ) := by
        have h1 : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) :=
          (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
        simpa using h1.const_sub xstar
      have hcomp : HasDerivAt (fun t : ℝ => G (xstar - t • v)) (fderiv ℝ G xstar (-v)) (0 : ℝ) := by
        have hfG : HasFDerivAt G (fderiv ℝ G xstar) (xstar - (0 : ℝ) • v) := by
          simpa using (hdiff xstar hxstarS.1).hasFDerivAt
        exact hfG.comp_hasDerivAt (0 : ℝ) hline
      let pr : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i
      have hpi : HasDerivAt (fun t : ℝ => G (xstar - t • v) i) (fderiv ℝ G xstar (-v) i) (0 : ℝ) :=
        by simpa [Function.comp_def, pr] using pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
      convert hpi using 1
      rw [map_neg, fderiv_eq_jacobian_mulVec, Pi.neg_apply]
    have hev_G : ∀ i, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), G (xstar - t • v) i < G xstar i := by
      intro i
      have hneg : -(jacobian G xstar *ᵥ v) i < 0 := neg_lt_zero.mpr (hJv_pos i)
      have hslope := (hderiv_at i).tendsto_slope_zero_right
      have hlt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          t⁻¹ • (G (xstar - t • v) i - G xstar i) < 0 := by
        have := hslope.eventually (gt_mem_nhds hneg)
        simpa [sub_zero] using this
      filter_upwards [hlt, self_mem_nhdsWithin] with t ht htpos
      rw [smul_eq_mul] at ht
      have hsub : G (xstar - t • v) i - G xstar i < 0 :=
        ((mul_neg_iff.mp ht).resolve_right fun h => by linarith [inv_pos.mpr htpos]).2
      linarith
    have hev_all_G : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i, G (xstar - t • v) i < G xstar i :=
      Filter.eventually_all.mpr hev_G
    have hev_box : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ i, a i < (xstar - t • v) i := by
      refine Filter.eventually_all.mpr fun i => ?_
      have hcont : Continuous (fun t : ℝ => (xstar - t • v) i) := by fun_prop
      have h0 : a i < (xstar - (0 : ℝ) • v) i := by simpa using hxstar_gt i
      exact (hcont.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    have hev_all : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        t ∈ Set.Ioi (0 : ℝ) ∧ (∀ i, G (xstar - t • v) i < G xstar i) ∧
          (∀ i, a i < (xstar - t • v) i) :=
      Filter.Eventually.and self_mem_nhdsWithin (hev_all_G.and hev_box)
    have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨t, ht_pos, htG, htbox⟩ := hev_all.exists
    let y : Fin (m + 1) → ℝ := xstar - t • v
    have hy_Icc : y ∈ Set.Icc a b :=
      ⟨fun i => (htbox i).le, fun i => by
        have h1 : y i ≤ xstar i := by
          simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_pos ht_pos (hv_pos i)]
        exact h1.trans (hxstarS.1.2 i)⟩
    have hy_ne : y ≠ a := fun h0 => by
      have hlt : a 0 < y 0 := htbox 0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hy_G : ∀ i, G y i ≤ G a i := fun i => (htG i).le.trans (hxstarS.2.2 i)
    have hy_S : y ∈ S := ⟨hy_Icc, hsep y hy_Icc hy_ne hy_G, hy_G⟩
    have hsum_le : ∑ i, xstar i ≤ ∑ i, y i := hxstar_min hy_S
    have hsum_lt : ∑ i, y i < ∑ i, xstar i := by
      have hrew : ∑ i, y i = (∑ i, xstar i) - t * ∑ i, v i := by
        simp [y, Finset.sum_sub_distrib, Finset.mul_sum]
      have hvsum : 0 < ∑ i : Fin (m + 1), v i :=
        Finset.sum_pos (fun i _ => hv_pos i) Finset.univ_nonempty
      linarith [mul_pos ht_pos hvsum]
    linarith

/-- **Gale–Nikaido global univalence theorem:** if `Ω = ∏ Ω_i` is a product of intervals and
`G : ℝ^n → ℝ^n` is differentiable on `Ω` with P-matrix Jacobian everywhere on `Ω`, then `G` is
injective on `Ω`. -/
theorem gale_nikaido_injOn (Ωi : Fin n → Set ℝ) (hconn : ∀ i, (Ωi i).OrdConnected)
    {G : (Fin n → ℝ) → Fin n → ℝ}
    (hdiff : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ G x)
    (hP : ∀ x ∈ Set.univ.pi Ωi, IsPMatrix (jacobian G x)) :
    Set.InjOn G (Set.univ.pi Ωi) := by
  intro a ha b hb hGab
  let s : Fin n → ℝ := fun i => if a i ≤ b i then 1 else -1
  have hs_sq : ∀ i, s i * s i = 1 := fun i => by simp only [s]; split_ifs <;> norm_num
  let D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x i => s i * x i
        map_add' := fun x y => by funext i; simp [mul_add]
        map_smul' := fun c x => by funext i; simp; ring }
  have hD_invol : ∀ x, D (D x) = x := fun x => by
    funext i; simp only [D, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, hs_sq i, one_mul]
  let a' := D a
  let b' := D b
  have hab' : ∀ i, a' i ≤ b' i := fun i => by
    simp only [a', b', D, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, s]
    split_ifs with h <;> linarith
  have hD_mem : ∀ y ∈ Set.Icc a' b', D y ∈ Set.univ.pi Ωi := by
    intro y hy i _
    have h1 := hy.1 i
    have h2 := hy.2 i
    simp only [a', b', D, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      s] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with h
    · simp only [one_mul] at h1 h2 ⊢
      exact (hconn i).out (ha i (Set.mem_univ i)) (hb i (Set.mem_univ i)) ⟨h1, h2⟩
    · simp only [neg_one_mul] at h1 h2 ⊢
      exact (hconn i).out (hb i (Set.mem_univ i)) (ha i (Set.mem_univ i))
        ⟨by linarith, by linarith⟩
  let G' : (Fin n → ℝ) → Fin n → ℝ := fun y => D (G (D y))
  have hG'_fderiv : ∀ y ∈ Set.Icc a' b',
      HasFDerivAt G' (D.comp ((fderiv ℝ G (D y)).comp D)) y := fun y hy =>
    D.hasFDerivAt.comp y ((hdiff (D y) (hD_mem y hy)).hasFDerivAt.comp y D.hasFDerivAt)
  have hG'_P : ∀ y ∈ Set.Icc a' b', IsPMatrix (jacobian G' y) := by
    intro y hy I
    have hsub : (jacobian G' y).submatrix (fun i : I => (i : Fin n)) (fun i : I => (i : Fin n)) =
        Matrix.diagonal (fun i : {i // i ∈ I} => s i.1) *
          (jacobian G (D y)).submatrix (fun i : I => (i : Fin n)) (fun i : I => (i : Fin n)) *
          Matrix.diagonal (fun i : {i // i ∈ I} => s i.1) := by
      ext i j
      simp only [Matrix.submatrix_apply, jacobian, (hG'_fderiv y hy).fderiv,
        ContinuousLinearMap.comp_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        D, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      have hsing : (fun k => s k * (Pi.single (j : Fin n) (1 : ℝ) : Fin n → ℝ) k) =
          s j.1 • Pi.single (j : Fin n) (1 : ℝ) := by
        funext k; simp [Pi.single_apply]; split_ifs with h <;> simp [h]
      rw [hsing, map_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hprod_sq : (∏ i : {i // i ∈ I}, s i.1) * (∏ i : {i // i ∈ I}, s i.1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => hs_sq i.1
    calc (∏ i : {i // i ∈ I}, s i.1) *
          ((jacobian G (D y)).submatrix (fun i : I => (i : Fin n))
            (fun i : I => (i : Fin n))).det *
          (∏ i : {i // i ∈ I}, s i.1)
        = ((∏ i : {i // i ∈ I}, s i.1) * (∏ i : {i // i ∈ I}, s i.1)) *
          ((jacobian G (D y)).submatrix (fun i : I => (i : Fin n))
            (fun i : I => (i : Fin n))).det := by ring
      _ = ((jacobian G (D y)).submatrix (fun i : I => (i : Fin n))
            (fun i : I => (i : Fin n))).det := by rw [hprod_sq, one_mul]
      _ > 0 := hP (D y) (hD_mem y hy) I
  have hG'_eq : G' b' = G' a' := by
    simp only [G', a', b', hD_invol, hGab]
  have hba' : b' = a' :=
    gale_nikaido_le_eq hab' (fun y hy => (hG'_fderiv y hy).differentiableAt) hG'_P
      (fun i => (congrFun hG'_eq i).le)
  have := congrArg D hba'
  simpa [a', b', hD_invol] using this.symm

/-! ## Section 3: Soulé's Theorem 1′ via Brouwer's fixed-point theorem -/

private lemma exists_perturbed_zero_near {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    {a : Fin n → ℝ} (ha : a ∈ Ω) (ha0 : IsNondegenerateZero F a) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall a r ⊆ Ω ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ x ∈ Metric.closedBall a r, -F x + ε • x = 0 := by
  let J := jacobian F a
  have hJ_unit : IsUnit J.det := isUnit_iff_ne_zero.mpr ha0.2
  let Jinv : Matrix (Fin n) (Fin n) ℝ := J⁻¹
  have hJinv_mul : Jinv * J = 1 := Matrix.nonsing_inv_mul J hJ_unit
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' Jinv)
  have hL_fderiv : ∀ h, L (fderiv ℝ F a h) = h := by
    intro h
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      fderiv_eq_jacobian_mulVec, Matrix.mulVec_mulVec, J, hJinv_mul, Matrix.one_mulVec]
  have hL_inj : ∀ y, L y = 0 → y = 0 := by
    intro y hy
    have h1 : J *ᵥ (Jinv *ᵥ y) = J *ᵥ 0 := congrArg (J *ᵥ ·) hy
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hΩ a ha
  set c : ℝ := 1 / (2 * (‖L‖ + 1))
  have hc_pos : 0 < c := by positivity
  have ho := (hF a ha).hasFDerivAt.isLittleO.bound hc_pos
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := ho
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  have hr_sub : Metric.closedBall a r ⊆ Ω := fun x hx =>
    hr₁ (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (lt_of_le_of_lt (min_le_left _ _)
      (half_lt_self hr₁_pos)))
  let ε₀ : ℝ := r / (2 * (‖L‖ + 1) * (‖a‖ + r + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨r, hr_pos, hr_sub, ε₀, hε₀_pos, fun ε hε_pos hε_le => ?_⟩
  let T : (Fin n → ℝ) → Fin n → ℝ := fun x => x - L (F x - ε • x)
  have hT_cont : ContinuousOn T (Metric.closedBall a r) := by
    have hFc : ContinuousOn F (Metric.closedBall a r) := fun x hx =>
      (hF x (hr_sub hx)).continuousAt.continuousWithinAt
    exact continuousOn_id.sub (L.continuous.comp_continuousOn
      (hFc.sub (by fun_prop : Continuous fun x : Fin n → ℝ => ε • x).continuousOn))
  have hT_maps : Set.MapsTo T (Metric.closedBall a r) (Metric.closedBall a r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have hx_r₂ : dist x a < r₂ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos))
    have hrem : ‖F x - fderiv ℝ F a (x - a)‖ ≤ c * ‖x - a‖ := by
      have := hr₂ hx_r₂
      simpa [ha0.1] using this
    have hT_rew : T x - a = -(L (F x - fderiv ℝ F a (x - a))) + ε • L x := by
      simp only [T, map_sub, map_smul, hL_fderiv]
      abel
    rw [hT_rew]
    have h1 : ‖-(L (F x - fderiv ℝ F a (x - a)))‖ ≤ r / 2 := by
      rw [norm_neg]
      calc ‖L (F x - fderiv ℝ F a (x - a))‖
          ≤ ‖L‖ * ‖F x - fderiv ℝ F a (x - a)‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (c * ‖x - a‖) := mul_le_mul_of_nonneg_left hrem (norm_nonneg L)
        _ ≤ (‖L‖ + 1) * (c * r) := by
            have hcr : c * ‖x - a‖ ≤ c * r := mul_le_mul_of_nonneg_left hx hc_pos.le
            nlinarith [norm_nonneg L]
        _ = r / 2 := by simp only [c]; field_simp [show (‖L‖ + 1 : ℝ) ≠ 0 by positivity]
    have hx_norm : ‖x‖ ≤ ‖a‖ + r := by
      calc ‖x‖ = ‖(x - a) + a‖ := by abel_nf
        _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ ‖a‖ + r := by linarith
    have h2 : ‖ε • L x‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      calc ε * ‖L x‖ ≤ ε * (‖L‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L.le_opNorm x) hε_pos.le
        _ ≤ ε₀ * ((‖L‖ + 1) * (‖a‖ + r + 1)) := by
            have hLx : ‖L‖ * ‖x‖ ≤ (‖L‖ + 1) * (‖a‖ + r + 1) := by
              nlinarith [norm_nonneg L, norm_nonneg x, norm_nonneg a]
            have h0 : 0 ≤ (‖L‖ + 1) * (‖a‖ + r + 1) := by positivity
            exact (mul_le_mul_of_nonneg_left hLx hε_pos.le).trans
              (mul_le_mul_of_nonneg_right hε_le h0)
        _ = r / 2 := by
            simp only [ε₀]
            have hne1 : (‖L‖ + 1 : ℝ) ≠ 0 := by positivity
            have hne2 : (‖a‖ + r + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2]
    calc ‖-(L (F x - fderiv ℝ F a (x - a))) + ε • L x‖
        ≤ ‖-(L (F x - fderiv ℝ F a (x - a)))‖ + ‖ε • L x‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 2 := add_le_add h1 h2
      _ = r := by ring
  obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall a r) (convex_closedBall a r)
    ⟨a, Metric.mem_closedBall_self hr_pos.le⟩ hT_cont hT_maps
  refine ⟨x, hx, ?_⟩
  have hL0 : L (F x - ε • x) = 0 := sub_eq_self.mp hfix
  have hFx := hL_inj _ hL0
  have : F x = ε • x := sub_eq_zero.mp hFx
  rw [this, neg_add_cancel]

/-- **Soulé (2003), Theorem 1′:** if every principal minor of `-J(x)` is nonnegative on
`Ω = ∏ Ω_i`, then `F` has at most one nondegenerate zero in `Ω`. -/
theorem eq_of_principalMinors_nonneg (Ωi : Fin n → Set ℝ) (hopen : ∀ i, IsOpen (Ωi i))
    (hconn : ∀ i, (Ωi i).OrdConnected) {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ F x)
    (hminor : ∀ x ∈ Set.univ.pi Ωi, ∀ I : Finset (Fin n),
      0 ≤ ((-jacobian F x).submatrix (fun i : I => (i : Fin n))
        (fun i : I => (i : Fin n))).det)
    {a b : Fin n → ℝ} (ha : a ∈ Set.univ.pi Ωi) (hb : b ∈ Set.univ.pi Ωi)
    (ha0 : IsNondegenerateZero F a) (hb0 : IsNondegenerateZero F b) :
    a = b := by
  by_contra hab
  have hΩ_open : IsOpen (Set.univ.pi Ωi) := isOpen_set_pi Set.finite_univ fun i _ => hopen i
  have hnorm_ab : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let r0 : ℝ := ‖a - b‖ / 3
  have hr0_pos : 0 < r0 := by positivity
  obtain ⟨ra', _, hra'_sub, εa', hεa'_pos, hza'⟩ :=
    exists_perturbed_zero_near (hΩ_open.inter Metric.isOpen_ball)
      (fun x hx => hF x hx.1) ⟨ha, Metric.mem_ball_self hr0_pos⟩ ha0
  obtain ⟨rb', _, hrb'_sub, εb', hεb'_pos, hzb'⟩ :=
    exists_perturbed_zero_near (hΩ_open.inter Metric.isOpen_ball)
      (fun x hx => hF x hx.1) ⟨hb, Metric.mem_ball_self hr0_pos⟩ hb0
  let ε : ℝ := min εa' εb'
  have hε_pos : 0 < ε := lt_min hεa'_pos hεb'_pos
  obtain ⟨x, hx, hGx⟩ := hza' ε hε_pos (min_le_left _ _)
  obtain ⟨y, hy, hGy⟩ := hzb' ε hε_pos (min_le_right _ _)
  have hx_mem : x ∈ Set.univ.pi Ωi := (hra'_sub hx).1
  have hy_mem : y ∈ Set.univ.pi Ωi := (hrb'_sub hy).1
  have hxy : x ≠ y := by
    intro hEq
    subst hEq
    have h1 : ‖x - a‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using (hra'_sub hx).2
    have h2 : ‖x - b‖ < r0 := by simpa [Metric.mem_ball, dist_eq_norm] using (hrb'_sub hy).2
    have htri : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
      have : a - b = -(x - a) + (x - b) := by abel
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    dsimp only [r0] at h1 h2
    linarith
  let G : (Fin n → ℝ) → Fin n → ℝ := fun z => -F z + ε • z
  have hG_fderiv : ∀ z ∈ Set.univ.pi Ωi,
      HasFDerivAt G (-(fderiv ℝ F z) + ε • ContinuousLinearMap.id ℝ (Fin n → ℝ)) z := fun z hz =>
    (hF z hz).hasFDerivAt.neg.add ((hasFDerivAt_id z).const_smul ε)
  have hG_jac : ∀ z ∈ Set.univ.pi Ωi,
      jacobian G z = -jacobian F z + ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro z hz
    ext i j
    simp only [jacobian, (hG_fderiv z hz).fderiv, add_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply]
  have hinj := gale_nikaido_injOn Ωi hconn
    (fun z hz => (hG_fderiv z hz).differentiableAt)
    (fun z hz => by rw [hG_jac z hz]; exact isPMatrix_add_smul_one (hminor z hz) hε_pos)
  exact hxy (hinj hx_mem hy_mem (hGx.trans hGy.symm))

/-! ## Section 4: Cycle decomposition and Soulé's Theorem 1 (Thomas' rule) -/

private lemma term_nonneg_of_not_hasPositiveCircuit {A : Matrix (Fin n) (Fin n) ℝ}
    (hno : ¬ HasPositiveCircuit A) :
    ∀ (k : ℕ) (I : Finset (Fin n)), I.card = k → ∀ σ : Equiv.Perm {i // i ∈ I},
      0 ≤ (Equiv.Perm.sign σ : ℝ) * ∏ i : {i // i ∈ I}, (-A (σ i).1 i.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro I hcard σ
    by_cases hI : I = ∅
    · subst hI
      have : IsEmpty {i // i ∈ (∅ : Finset (Fin n))} := ⟨fun ⟨_, hx⟩ => by simp at hx⟩
      have hσ : σ = 1 := Subsingleton.elim σ 1
      subst hσ
      simp
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
      let x : {i // i ∈ I} := ⟨x₀, hx₀⟩
      by_cases hfix : σ x = x
      · -- 1-cycle at `x`: `A x₀ x₀ ≤ 0`, so `-A x₀ x₀ ≥ 0`, and induct on `I.erase x₀`.
        have hdiag : A x₀ x₀ ≤ 0 := by
          by_contra hpos
          push Not at hpos
          refine hno ⟨0, fun _ => x₀, fun i j _ => Fin.ext (by omega), ?_⟩
          simpa using hpos
        let J : Finset (Fin n) := I.erase x₀
        have hJcard : J.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hx₀
        let τ : Equiv.Perm {i // i ∈ J} :=
          { toFun := fun y => ⟨(σ ⟨y.1, Finset.mem_of_mem_erase y.2⟩).1,
              Finset.mem_erase.mpr ⟨fun heq => by
                have h1 : σ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = x := Subtype.ext heq
                have h2 := σ.injective (h1.trans hfix.symm)
                exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h2),
                (σ ⟨y.1, Finset.mem_of_mem_erase y.2⟩).2⟩⟩
            invFun := fun y => ⟨(σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).1,
              Finset.mem_erase.mpr ⟨fun heq => by
                have h1 : σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = x := Subtype.ext heq
                have h2 : ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = σ x := by
                  rw [← h1, σ.apply_symm_apply]
                rw [hfix] at h2
                exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h2),
                (σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).2⟩⟩
            left_inv := fun y =>
              Subtype.ext (congrArg (Subtype.val : {i // i ∈ I} → Fin n)
                (σ.symm_apply_apply ⟨y.1, Finset.mem_of_mem_erase y.2⟩))
            right_inv := fun y =>
              Subtype.ext (congrArg (Subtype.val : {i // i ∈ I} → Fin n)
                (σ.apply_symm_apply ⟨y.1, Finset.mem_of_mem_erase y.2⟩)) }
        let e : {i // i ∈ J} ≃ {y : {i // i ∈ I} // y ≠ x} :=
          { toFun := fun y => ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
              fun h => (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
            invFun := fun y => ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let τ' : Equiv.Perm {y : {i // i ∈ I} // y ≠ x} := e.symm.trans (τ.trans e)
        have hof : Equiv.Perm.ofSubtype τ' = σ := by
          refine Equiv.ext fun y => ?_
          by_cases hy : y = x
          · subst hy
            rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), hfix]
          · exact Equiv.Perm.ofSubtype_apply_of_mem τ' hy
        have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by
          rw [← hof, Equiv.Perm.sign_ofSubtype]
          have hconj : τ' = e.permCongr τ := rfl
          rw [hconj, Equiv.Perm.sign_permCongr]
        have hprod : (∏ i : {i // i ∈ I}, (-A (σ i).1 i.1)) =
            (-A x₀ x₀) * ∏ i : {i // i ∈ J}, (-A (τ i).1 i.1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
          have hxterm : -A (σ x).1 x.1 = -A x₀ x₀ := by rw [hfix]
          rw [hxterm]
          congr 1
          refine Finset.prod_bij (fun y _ => ⟨y.1, Finset.mem_erase.mpr
            ⟨fun h => (Finset.mem_erase.mp ‹_›).1 (Subtype.ext h), y.2⟩⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro y₁ _ y₂ _ heq
            exact Subtype.ext (congrArg (Subtype.val : {i // i ∈ J} → Fin n) heq)
          · intro z _
            exact ⟨⟨z.1, Finset.mem_of_mem_erase z.2⟩,
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩, rfl⟩
          · intro _ _; rfl
        rw [hsign, hprod]
        have hih := ih J.card hJcard J rfl τ
        have hneg : 0 ≤ -A x₀ x₀ := neg_nonneg.mpr hdiag
        nlinarith
      · -- Cycle `c = σ.cycleOf x` of length `L ≥ 2`.
        let c := σ.cycleOf x
        have hcx : c x ≠ x := by rw [Equiv.Perm.cycleOf_apply_self]; exact hfix
        have hc_cyc : c.IsCycle := σ.isCycle_cycleOf hfix
        let L : ℕ := c.support.card
        have hL_ge2 : 2 ≤ L := hc_cyc.two_le_card_support
        have hL_pos : 0 < L := by omega
        -- Factor `σ = c * ρ` where `ρ := c⁻¹ * σ` fixes `c.support`.
        let ρ : Equiv.Perm {i // i ∈ I} := c⁻¹ * σ
        have hσ_eq : σ = c * ρ := by simp [ρ]
        have hdisj : Equiv.Perm.Disjoint c ρ := by
          intro y
          by_cases hy : σ.SameCycle x y
          · right
            simp only [ρ, Equiv.Perm.mul_apply, c]
            rw [← hy.cycleOf_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          · left
            exact Equiv.Perm.cycleOf_apply_of_not_sameCycle hy
        have hρ_fix : ∀ y ∈ c.support, ρ y = y := fun y hy =>
          (hdisj y).resolve_left (Equiv.Perm.mem_support.mp hy)
        have hsign_c : (Equiv.Perm.sign c : ℝ) = (-1 : ℝ) ^ (L - 1) := by
          have h1 : Equiv.Perm.sign c = -(-1 : ℤˣ) ^ L := hc_cyc.sign
          have h2 : (-(-1 : ℤˣ) ^ L : ℤ) = (-1 : ℤ) ^ (L - 1) := by
            rcases Nat.exists_eq_succ_of_ne_zero hL_pos.ne' with ⟨m, hm⟩
            rw [hm]
            simp [pow_succ]
          calc (Equiv.Perm.sign c : ℝ) = ((Equiv.Perm.sign c : ℤ) : ℝ) := by norm_cast
            _ = (((-(-1 : ℤˣ) ^ L : ℤˣ) : ℤ) : ℝ) := by rw [h1]
            _ = ((-1 : ℤ) ^ (L - 1) : ℝ) := by exact_mod_cast h2
            _ = (-1 : ℝ) ^ (L - 1) := by norm_cast
        -- Split product over `c.support` and `c.supportᶜ`.
        have hprod_split : (∏ i : {i // i ∈ I}, (-A (σ i).1 i.1)) =
            (∏ i ∈ c.support, (-A (c i).1 i.1)) *
              (∏ i ∈ c.supportᶜ, (-A (ρ i).1 i.1)) := by
          rw [← Finset.prod_mul_prod_compl c.support]
          congr 1
          · refine Finset.prod_congr rfl fun y hy => ?_
            rw [hσ_eq, Equiv.Perm.mul_apply, hρ_fix y hy]
          · refine Finset.prod_congr rfl fun y hy => ?_
            have hcy : c y = y := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hy)
            have hρy : ρ y ∉ c.support := fun hmem => by
              have := hρ_fix (ρ y) hmem
              exact Finset.mem_compl.mp hy (ρ.injective this ▸ hmem)
            rw [hσ_eq, Equiv.Perm.mul_apply, Equiv.Perm.notMem_support.mp hρy]
        -- Show `(-1)^(L - 1) * ∏ i ∈ c.support, (-A (c i).1 i.1) ≥ 0` via `hno`.
        have hcyc_nonneg : 0 ≤ (Equiv.Perm.sign c : ℝ) * ∏ i ∈ c.support, (-A (c i).1 i.1) := by
          rw [hsign_c]
          have hpull : (∏ i ∈ c.support, (-A (c i).1 i.1)) =
              (-1 : ℝ) ^ L * ∏ i ∈ c.support, A (c i).1 i.1 := by
            calc ∏ i ∈ c.support, (-A (c i).1 i.1)
                = ∏ i ∈ c.support, ((-1 : ℝ) * A (c i).1 i.1) :=
                  Finset.prod_congr rfl fun _ _ => neg_eq_neg_one_mul _
              _ = (-1 : ℝ) ^ L * ∏ i ∈ c.support, A (c i).1 i.1 := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const]
          rw [hpull, ← mul_assoc]
          have hpow : (-1 : ℝ) ^ (L - 1) * (-1 : ℝ) ^ L = -1 := by
            rcases Nat.exists_eq_succ_of_ne_zero hL_pos.ne' with ⟨m, hm⟩
            rw [hm, Nat.succ_sub_one, ← pow_add, show m + (m + 1) = 2 * m + 1 by omega, pow_succ,
              pow_mul]
            norm_num
          rw [hpow, neg_one_mul, neg_nonneg]
          by_contra hpos
          push Not at hpos
          rcases Nat.exists_eq_succ_of_ne_zero hL_pos.ne' with ⟨m, hm⟩
          have hord : orderOf c = m + 1 := by
            rw [hc_cyc.orderOf]; exact hm
          let v : Fin (m + 1) → Fin n := fun j => ((c ^ (j : ℕ)) x).1
          have hv_inj : Function.Injective v := by
            have hpow_one : ∀ d : ℕ, (c ^ d) x = x → c ^ d = 1 := by
              intro d hd
              refine Equiv.ext fun y => ?_
              rw [Equiv.Perm.one_apply]
              by_cases hy : c y = y
              · clear hd
                induction d with
                | zero => simp
                | succ d ihd => rw [pow_succ', Equiv.Perm.mul_apply, ihd, hy]
              · obtain ⟨r, hr⟩ := hc_cyc.sameCycle hcx hy
                rw [← hr, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← _root_.zpow_add,
                  add_comm, _root_.zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hd]
            intro j₁ j₂ heq
            have hsub : (c ^ (j₁ : ℕ)) x = (c ^ (j₂ : ℕ)) x := Subtype.ext heq
            wlog hle : (j₁ : ℕ) ≤ (j₂ : ℕ) generalizing j₁ j₂
            · exact (this heq.symm hsub.symm (by omega)).symm
            have hdiff : (c ^ ((j₂ : ℕ) - (j₁ : ℕ))) x = x := by
              apply (c ^ (j₁ : ℕ)).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hsub]
            have h1 : c ^ ((j₂ : ℕ) - (j₁ : ℕ)) = 1 := hpow_one _ hdiff
            have hdvd : orderOf c ∣ (j₂ : ℕ) - (j₁ : ℕ) := orderOf_dvd_of_pow_eq_one h1
            have hzero : (j₂ : ℕ) - (j₁ : ℕ) = 0 :=
              Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            exact Fin.ext (by omega)
          have hv_step : ∀ j : Fin (m + 1), v (j + 1) = (c ((c ^ (j : ℕ)) x)).1 := by
            intro j
            simp only [v]
            by_cases hlast : (j : ℕ) + 1 < m + 1
            · have hlt_last : j < Fin.last m := Fin.lt_def.mpr (by simp [Fin.last]; omega)
              have hval : ((j + 1 : Fin (m + 1)) : ℕ) = (j : ℕ) + 1 :=
                Fin.val_add_one_of_lt hlt_last
              rw [hval, pow_succ', Equiv.Perm.mul_apply]
            · have hj_eq : (j : ℕ) = m := by omega
              have hj_last : j = Fin.last m := Fin.ext hj_eq
              have hval : ((j + 1 : Fin (m + 1)) : ℕ) = 0 := by
                rw [Fin.val_add_one]; simp [hj_last]
              rw [hval, pow_zero, Equiv.Perm.one_apply]
              have hord' : c ^ (m + 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
              have : c ((c ^ m) x) = (c ^ (m + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
              rw [hj_eq, this, hord', Equiv.Perm.one_apply]
          have hprod_eq : (∏ j : Fin (m + 1), A (v (j + 1)) (v j)) =
              ∏ i ∈ c.support, A (c i).1 i.1 := by
            refine Finset.prod_bij (fun j _ => (c ^ (j : ℕ)) x) ?_ ?_ ?_ ?_
            · intro j _
              rw [Equiv.Perm.mem_support]
              intro h1
              have h2 : (c ^ (j : ℕ)) (c x) = (c ^ (j : ℕ)) x := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, h1]
              exact hcx ((c ^ (j : ℕ)).injective h2)
            · intro j₁ _ j₂ _ heq
              exact hv_inj (congrArg Subtype.val heq)
            · intro y hy
              have hsc : c.SameCycle x y := hc_cyc.sameCycle hcx (Equiv.Perm.mem_support.mp hy)
              obtain ⟨r, hr⟩ := hsc
              have hr_mod : (c ^ ((r % (m + 1 : ℤ)).toNat)) x = y := by
                have hz : (c ^ r) x = (c ^ (r % (m + 1 : ℤ))) x := by
                  have hdiv : r = (m + 1 : ℤ) * (r / (m + 1 : ℤ)) + r % (m + 1 : ℤ) :=
                    (Int.mul_ediv_add_emod r (m + 1 : ℤ)).symm
                  conv_lhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul]
                  have h1 : c ^ (m + 1 : ℤ) = 1 := by
                    norm_cast; rw [← hord, pow_orderOf_eq_one]
                  rw [h1, _root_.one_zpow, one_mul]
                have hnn : 0 ≤ r % (m + 1 : ℤ) := Int.emod_nonneg r (by positivity)
                have hnat : ((r % (m + 1 : ℤ)).toNat : ℤ) = r % (m + 1 : ℤ) :=
                  Int.toNat_of_nonneg hnn
                calc (c ^ ((r % (m + 1 : ℤ)).toNat)) x
                    = (c ^ (((r % (m + 1 : ℤ)).toNat : ℤ))) x := by rw [zpow_natCast]
                  _ = (c ^ (r % (m + 1 : ℤ))) x := by rw [hnat]
                  _ = (c ^ r) x := hz.symm
                  _ = y := hr
              have hlt : (r % (m + 1 : ℤ)).toNat < m + 1 := by
                have := Int.emod_lt_of_pos r (by positivity : (0 : ℤ) < (m + 1 : ℤ))
                omega
              exact ⟨⟨(r % (m + 1 : ℤ)).toNat, hlt⟩, Finset.mem_univ _, hr_mod⟩
            · intro j _; rw [hv_step j]
          exact hno ⟨m, v, hv_inj, hprod_eq.symm ▸ hpos⟩
        -- Apply IH to the restriction of `ρ` to `J = I \ image Subtype.val c.support`.
        let J : Finset (Fin n) := (c.supportᶜ).image Subtype.val
        have hJ_sub : J ⊆ I := fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨y, _, rfl⟩; exact y.2
        have hJcard : J.card < k := by
          have hx_in : x ∈ c.support := Equiv.Perm.mem_support.mpr hcx
          have hx_notJ : x₀ ∉ J := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
            have : y = x := Subtype.ext hyx
            subst this
            exact Finset.mem_compl.mp hy hx_in
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hJ_sub, fun hEq => hx_notJ (hEq ▸ hx₀)⟩)
        let e : {i // i ∈ J} ≃ {y : {i // i ∈ I} // y ∈ c.supportᶜ} :=
          { toFun := fun z => ⟨⟨z.1, hJ_sub z.2⟩, by
              rcases Finset.mem_image.mp z.2 with ⟨y, hy, hyz⟩
              have : (⟨z.1, hJ_sub z.2⟩ : {i // i ∈ I}) = y := Subtype.ext hyz.symm
              rwa [this]⟩
            invFun := fun y => ⟨y.1.1, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hρ_stab : ∀ y : {i // i ∈ I}, y ∈ c.supportᶜ → ρ y ∈ c.supportᶜ := fun y hy => by
          rw [Finset.mem_compl] at hy ⊢
          intro hmem
          exact hy (ρ.injective (hρ_fix (ρ y) hmem) ▸ hmem)
        have hρ_inv_stab : ∀ y : {i // i ∈ I}, y ∈ c.supportᶜ → ρ.symm y ∈ c.supportᶜ :=
          fun y hy => by
            rw [Finset.mem_compl] at hy ⊢
            intro hmem
            have := hρ_fix (ρ.symm y) hmem
            rw [ρ.apply_symm_apply] at this
            exact hy (this ▸ hmem)
        let ρ' : Equiv.Perm {y : {i // i ∈ I} // y ∈ c.supportᶜ} :=
          { toFun := fun y => ⟨ρ y.1, hρ_stab y.1 y.2⟩
            invFun := fun y => ⟨ρ.symm y.1, hρ_inv_stab y.1 y.2⟩
            left_inv := fun y => Subtype.ext (ρ.symm_apply_apply y.1)
            right_inv := fun y => Subtype.ext (ρ.apply_symm_apply y.1) }
        let τ : Equiv.Perm {i // i ∈ J} := e.trans (ρ'.trans e.symm)
        have hof : Equiv.Perm.ofSubtype ρ' = ρ := by
          refine Equiv.ext fun y => ?_
          by_cases hy : y ∈ c.supportᶜ
          · exact Equiv.Perm.ofSubtype_apply_of_mem ρ' hy
          · rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ' hy]
            exact (hρ_fix y (by simpa using hy)).symm
        have hsign_ρ : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
          rw [← hof, Equiv.Perm.sign_ofSubtype]
          have hconj : τ = e.symm.permCongr ρ' := rfl
          rw [hconj, Equiv.Perm.sign_permCongr]
        have hprod_ρ : (∏ i ∈ c.supportᶜ, (-A (ρ i).1 i.1)) =
            ∏ i : {i // i ∈ J}, (-A (τ i).1 i.1) := by
          rw [← Finset.prod_coe_sort]
          refine Finset.prod_bij (fun y _ => e.symm y) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => e.symm.injective h)
            (fun z _ => ⟨e z, Finset.mem_univ _, e.symm_apply_apply z⟩)
            (fun y _ => by simp [τ, ρ', e])
        have hih := ih J.card hJcard J rfl τ
        rw [hprod_split, hσ_eq, map_mul, Units.val_mul, Int.cast_mul, hsign_ρ, hprod_ρ]
        have : ((Equiv.Perm.sign c : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
            ((∏ i ∈ c.support, (-A (c i).1 i.1)) * ∏ i : {i // i ∈ J}, (-A (τ i).1 i.1)) =
            ((Equiv.Perm.sign c : ℝ) * ∏ i ∈ c.support, (-A (c i).1 i.1)) *
            ((Equiv.Perm.sign τ : ℝ) * ∏ i : {i // i ∈ J}, (-A (τ i).1 i.1)) := by ring
        rw [this]
        exact mul_nonneg hcyc_nonneg hih

private lemma det_neg_submatrix_nonneg_of_not_hasPositiveCircuit {A : Matrix (Fin n) (Fin n) ℝ}
    (hno : ¬ HasPositiveCircuit A) (I : Finset (Fin n)) :
    0 ≤ ((-A).submatrix (fun i : I => (i : Fin n)) (fun i : I => (i : Fin n))).det := by
  rw [Matrix.det_apply]
  refine Finset.sum_nonneg fun σ _ => ?_
  simpa [Units.smul_def, zsmul_eq_mul] using
    term_nonneg_of_not_hasPositiveCircuit hno I.card I rfl σ

/-- **Thomas' rule** (Soulé 2003, Theorem 1): two distinct nondegenerate zeros in a product of open
intervals force a positive circuit in `σ τ_I J(x)` for some `x ∈ Ω`. -/
theorem exists_hasPositiveCircuit (Ωi : Fin n → Set ℝ) (hopen : ∀ i, IsOpen (Ωi i))
    (hconn : ∀ i, (Ωi i).OrdConnected) {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ F x) {a b : Fin n → ℝ}
    (ha : a ∈ Set.univ.pi Ωi) (hb : b ∈ Set.univ.pi Ωi) (hab : a ≠ b)
    (ha0 : IsNondegenerateZero F a) (hb0 : IsNondegenerateZero F b)
    (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∃ x ∈ Set.univ.pi Ωi, HasPositiveCircuit (permRows σ (tauSign I (jacobian F x))) := by
  by_contra hno
  push Not at hno
  let P : Matrix (Fin n) (Fin n) ℝ := permRows σ (tauSign I (1 : Matrix (Fin n) (Fin n) ℝ))
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' P)
  let G : (Fin n → ℝ) → Fin n → ℝ := fun x => L (F x)
  have hL_apply : ∀ y i, L y i = if σ.symm i ∈ I then -y (σ.symm i) else y (σ.symm i) := by
    intro y i
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, P, permRows, tauSign, Matrix.one_apply]
    by_cases hi : σ.symm i ∈ I
    · simp only [hi, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      simp [Finset.sum_ite_eq]
    · simp only [hi, ↓reduceIte]
      simp [Finset.sum_ite_eq]
  have hG_fderiv : ∀ x ∈ Set.univ.pi Ωi, HasFDerivAt G (L.comp (fderiv ℝ F x)) x := fun x hx =>
    L.hasFDerivAt.comp x (hF x hx).hasFDerivAt
  have hG_jac : ∀ x ∈ Set.univ.pi Ωi,
      jacobian G x = permRows σ (tauSign I (jacobian F x)) := by
    intro x hx
    ext i j
    simp only [jacobian, (hG_fderiv x hx).fderiv, ContinuousLinearMap.comp_apply,
      permRows, tauSign]
    exact hL_apply _ i
  have hP_det_ne : P.det ≠ 0 := by
    let D0 : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => if i ∈ I then (-1 : ℝ) else 1
    have hP_eq : P = D0.submatrix σ.symm id := by
      ext i j
      simp only [P, permRows, tauSign, D0, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hP_eq, Matrix.det_permute, Matrix.det_diagonal]
    have h1 : (Equiv.Perm.sign σ.symm : ℝ) ≠ 0 := by
      exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ.symm)
    have h2 : (∏ i : Fin n, if i ∈ I then (-1 : ℝ) else (1 : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num
    exact mul_ne_zero h1 h2
  have hG_mul : ∀ x ∈ Set.univ.pi Ωi, jacobian G x = P * jacobian F x := by
    intro x hx
    ext i j
    rw [hG_jac x hx]
    simp only [permRows, tauSign, Matrix.mul_apply, P, Matrix.one_apply]
    by_cases hi : σ.symm i ∈ I
    · simp only [hi, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
      simp [Finset.sum_ite_eq]
    · simp only [hi, ↓reduceIte]
      simp [Finset.sum_ite_eq]
  have haG : IsNondegenerateZero G a := by
    refine ⟨by simp [G, ha0.1], ?_⟩
    rw [hG_mul a ha, Matrix.det_mul]
    exact mul_ne_zero hP_det_ne ha0.2
  have hbG : IsNondegenerateZero G b := by
    refine ⟨by simp [G, hb0.1], ?_⟩
    rw [hG_mul b hb, Matrix.det_mul]
    exact mul_ne_zero hP_det_ne hb0.2
  have hminor : ∀ x ∈ Set.univ.pi Ωi, ∀ J : Finset (Fin n),
      0 ≤ ((-jacobian G x).submatrix (fun i : J => (i : Fin n))
        (fun i : J => (i : Fin n))).det := fun x hx J => by
    rw [hG_jac x hx]
    exact det_neg_submatrix_nonneg_of_not_hasPositiveCircuit (hno x hx) J
  exact hab (eq_of_principalMinors_nonneg Ωi hopen hconn
    (fun x hx => (hG_fderiv x hx).differentiableAt) hminor ha hb haG hbG)

end Domains.Biology.Dynamics.ThomasRule
