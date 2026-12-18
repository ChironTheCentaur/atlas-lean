/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian
public import MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Eigenvalue counts from symmetric elimination

For a symmetric square matrix `A` over a field, `ldlPivots A` runs symmetric Gaussian
elimination without pivoting: it records the pivot `A₀₀`, replaces the trailing block by its
Schur complement `A_{ij} - A_{i0} A_{0j} / A_{00}`, and recurses; it fails (`none`) on a zero
pivot. It is computable, so its output on a concrete rational matrix can be checked by `decide`.

* `ldlPivots_sound`: if `ldlPivots A = some d`, the quadratic form of `A` is `∑ᵢ dᵢ (L x)ᵢ²` for
  an injective linear map `L` (completing the square, one pivot at a time).
* `lt_eigenvalues_of_sumSq` and `eigenvalues_le_of_sumSq`: for a real symmetric `A` and a real
  `t`, if the quadratic form of `A - t I` is `∑ᵢ dᵢ (L x)ᵢ²` with `L` injective and `p` of the
  `dᵢ` positive, then the sorted eigenvalues satisfy `t < μ_l` for `l < p` and `μ_l ≤ t` for
  `p ≤ l` (Sylvester's law of inertia, in the one-sided form proved through the Courant–Fischer
  principle of `CourantFischer` and `CauchyInterlacing`).
* `abs_eigenvalues_le_of_rowSum_le`: the Gershgorin bound `|μ_l| ≤ g` when every absolute row
  sum is at most `g`.
* `lt_eigenvalues_of_ldlPivots` and `eigenvalues_le_of_ldlPivots` combine the two for a rational
  matrix and a rational threshold, so that one `decide` on rationals bounds a real eigenvalue.

The sorted eigenvalues are `LinearMap.IsSymmetric.eigenvalues` of `Matrix.toEuclideanLin A`,
in decreasing order, as in `Matrix.IsHermitian.eigenvalues₀`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Module

namespace MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

/-! ## Symmetric elimination without pivoting -/

section Elimination

variable {K : Type*} [Field K]

/-- The Schur complement of the pivot `A₀₀` in a matrix indexed by `Fin (n + 1)`:
`A_{i+1, j+1} - A_{i+1, 0} A_{0, j+1} / A_{00}`. -/
def schurStep {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- **Symmetric elimination without pivoting.** The list of pivots of `A`, or `none` when a
zero pivot is met. -/
def ldlPivots [DecidableEq K] : {n : ℕ} → Matrix (Fin n) (Fin n) K → Option (Fin n → K)
  | 0, _ => some Fin.elim0
  | _ + 1, A => if A 0 0 = 0 then none else (ldlPivots (schurStep A)).map (Fin.cons (A 0 0))

/-- The quadratic form `∑ᵢ ∑ⱼ xᵢ Aᵢⱼ xⱼ`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : K :=
  ∑ i, ∑ j, x i * A i j * x j

theorem quadForm_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Fin (n + 1) → K) :
    quadForm A x = x 0 * A 0 0 * x 0 + ∑ j : Fin n, x 0 * A 0 j.succ * x j.succ
      + ∑ i : Fin n, x i.succ * A i.succ 0 * x 0
      + ∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ := by
  unfold quadForm
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => Fin.sum_univ_succ _,
    Finset.sum_add_distrib]
  ring

/-- Completing the square at the pivot `A₀₀`. -/
theorem quadForm_eq_schurStep {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : ∀ i j, A i j = A j i) (ha : A 0 0 ≠ 0) (x : Fin (n + 1) → K) :
    quadForm A x = A 0 0 * (x 0 + (∑ j : Fin n, A 0 j.succ * x j.succ) / A 0 0) ^ 2
      + quadForm (schurStep A) (Fin.tail x) := by
  rw [quadForm_succ]
  unfold quadForm schurStep
  simp only [Matrix.of_apply, Fin.tail]
  have hsym : ∑ i : Fin n, x i.succ * A i.succ 0 * x 0 = ∑ j : Fin n, x 0 * A 0 j.succ * x j.succ :=
    Finset.sum_congr rfl fun i _ => by rw [hA i.succ 0]; ring
  have hsq : ∑ i : Fin n, ∑ j : Fin n, x i.succ * (A i.succ 0 * A 0 j.succ / A 0 0) * x j.succ
      = (∑ j : Fin n, A 0 j.succ * x j.succ) ^ 2 / A 0 0 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA i.succ 0]
    field_simp
  have hsplit : ∑ i : Fin n, ∑ j : Fin n,
      x i.succ * (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) * x j.succ
      = ∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ
        - ∑ i : Fin n, ∑ j : Fin n, x i.succ * (A i.succ 0 * A 0 j.succ / A 0 0) * x j.succ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlin : ∑ j : Fin n, x 0 * A 0 j.succ * x j.succ
      = x 0 * ∑ j : Fin n, A 0 j.succ * x j.succ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsym, hsplit, hsq, hlin]
  generalize ∑ j : Fin n, A 0 j.succ * x j.succ = s
  generalize ∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ = q
  field_simp
  ring

/-- The change of variables of one elimination step, followed by `L` on the trailing
coordinates: `x ↦ (x₀ + (∑ⱼ A₀ⱼ xⱼ) / A₀₀, L (tail x))`. -/
def stepMap {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (L : (Fin n → K) →ₗ[K] (Fin n → K)) : (Fin (n + 1) → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun x := Fin.cons (x 0 + (∑ j : Fin n, A 0 j.succ * x j.succ) / A 0 0) (L (Fin.tail x))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    · simp only [Fin.cons_succ, Pi.add_apply]
      rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, map_add, Pi.add_apply]
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show ∑ j : Fin n, A 0 j.succ * (c * x j.succ) = c * ∑ j : Fin n, A 0 j.succ * x j.succ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
      ring
    · simp only [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply]
      rw [show Fin.tail (c • x) = c • Fin.tail x from rfl, map_smul, Pi.smul_apply]

theorem stepMap_injective {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    {L : (Fin n → K) →ₗ[K] (Fin n → K)} (hL : Function.Injective L) :
    Function.Injective (stepMap A L) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 := congrFun hx 0
  have htail : L (Fin.tail x) = 0 := by
    funext i
    simpa [stepMap] using congrFun hx i.succ
  have ht : Fin.tail x = 0 := hL (by rw [htail, map_zero])
  have hs : ∀ j : Fin n, x j.succ = 0 := fun j => congrFun ht j
  simp only [stepMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, hs, mul_zero,
    Finset.sum_const_zero, zero_div, add_zero, Pi.zero_apply] at h0
  funext i
  refine Fin.cases h0 (fun j => hs j) i

/-- **Soundness of symmetric elimination.** If `ldlPivots A = some d` for a symmetric `A`, then
`∑ᵢ ∑ⱼ xᵢ Aᵢⱼ xⱼ = ∑ᵢ dᵢ (L x)ᵢ²` for an injective linear map `L`. -/
theorem ldlPivots_sound [DecidableEq K] :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K), (∀ i j, A i j = A j i) →
    ∀ {d : Fin n → K}, ldlPivots A = some d →
    ∃ L : (Fin n → K) →ₗ[K] (Fin n → K), Function.Injective L ∧
      ∀ x, quadForm A x = ∑ i, d i * (L x i) ^ 2
  | 0, A, _, d, _ => ⟨LinearMap.id, Function.injective_id, fun x => by simp [quadForm]⟩
  | n + 1, A, hA, d, h => by
    unfold ldlPivots at h
    split_ifs at h with ha
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
    have hS : ∀ i j, schurStep A i j = schurStep A j i := fun i j => by
      simp only [schurStep, Matrix.of_apply]
      rw [hA i.succ j.succ, hA i.succ 0, hA 0 j.succ]
      ring
    obtain ⟨L, hL, hq⟩ := ldlPivots_sound (schurStep A) hS hd'
    refine ⟨stepMap A L, stepMap_injective A hL, fun x => ?_⟩
    rw [quadForm_eq_schurStep A hA ha, hq, Fin.sum_univ_succ]
    simp [stepMap]

/-- `ldlPivots` commutes with an injective ring homomorphism applied entrywise. -/
theorem ldlPivots_map [DecidableEq K] {L : Type*} [Field L] [DecidableEq L] (φ : K →+* L) :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
      ldlPivots (A.map φ) = (ldlPivots A).map (fun d => φ ∘ d)
  | 0, A => by simp only [ldlPivots, Option.map_some]; congr 1; funext i; exact i.elim0
  | n + 1, A => by
    have hS : schurStep (A.map φ) = (schurStep A).map φ := by
      ext i j
      simp [schurStep, map_sub, map_mul, map_div₀]
    simp only [ldlPivots, Matrix.map_apply, map_eq_zero, hS, ldlPivots_map φ (schurStep A)]
    split_ifs
    · rfl
    · rw [Option.map_map, Option.map_map]
      congr 1
      funext d i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp

end Elimination

/-! ## Eigenvalue bounds from a sum of squares -/

section Inertia

open MathlibExt.Analysis.InnerProductSpace.CourantFischer
open MathlibExt.Analysis.InnerProductSpace.CauchyInterlacing

variable {n : ℕ}

/-- The sorted eigenvalues `μ₀ ≥ μ₁ ≥ ⋯ ≥ μ_{n-1}` (with multiplicity) of a real symmetric
matrix: `LinearMap.IsSymmetric.eigenvalues` of `Matrix.toEuclideanLin A`. -/
noncomputable def sortedEigenvalues {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Fin n → ℝ :=
  (_root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin

theorem toEuclideanLin_apply_coord (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (toEuclideanLin A x) i = ∑ j, A i j * x j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The Rayleigh form of `toEuclideanLin A` is the quadratic form of `A`. -/
theorem rayleighForm_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rayleighForm (toEuclideanLin A) x = quadForm A (fun i => x i) := by
  simp only [rayleighForm, RCLike.re_to_real, PiLp.inner_apply, toEuclideanLin_apply_coord,
    quadForm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show inner ℝ (∑ j, A i j * x j) (x i) = x i * ∑ j, A i j * x j from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem quadForm_sub_smul_one (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    quadForm (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) x = quadForm A x - t * ∑ i, x i ^ 2 := by
  simp only [quadForm, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The rank of the coordinate subspace `{y | yᵢ = 0 for i ∉ s}` is `#s`. -/
theorem finrank_coordSubspace (s : Finset (Fin n)) :
    finrank ℝ ((⨅ i ∈ ((sᶜ : Finset (Fin n)) : Set (Fin n)),
      LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) : Submodule ℝ (Fin n → ℝ))
      = s.card := by
  rw [(LinearMap.iInfKerProjEquiv ℝ (fun _ : Fin n => ℝ) (I := (s : Set (Fin n)))
      (J := ((sᶜ : Finset (Fin n)) : Set (Fin n))) (by
        rw [Finset.coe_compl]; exact disjoint_compl_right) (by
        intro i _; by_cases h : i ∈ s <;> simp)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  simp

theorem mem_coordSubspace {s : Finset (Fin n)} {y : Fin n → ℝ} :
    y ∈ ((⨅ i ∈ ((sᶜ : Finset (Fin n)) : Set (Fin n)),
      LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) : Submodule ℝ (Fin n → ℝ))
      ↔ ∀ i, i ∉ s → y i = 0 := by
  simp [Submodule.mem_iInf]

/-- The pull-back of a coordinate subspace by an injective change of variables, as a subspace
of `EuclideanSpace ℝ (Fin n)`, and its rank. -/
theorem exists_pullback_coordSubspace (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hL : Function.Injective L) (s : Finset (Fin n)) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), finrank ℝ V = s.card ∧
      ∀ x ∈ V, ∀ i, i ∉ s → L (fun j => x j) i = 0 := by
  let F : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (LinearEquiv.ofInjectiveEndo L hL)
  refine ⟨Submodule.comap (F : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ))
    (⨅ i ∈ ((sᶜ : Finset (Fin n)) : Set (Fin n)),
      LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)), ?_, ?_⟩
  · rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_coordSubspace]
  · intro x hx i hi
    exact mem_coordSubspace.mp (Submodule.mem_comap.mp hx) i hi

/-- **Lower bound from positive pivots.** If the quadratic form of `A - t I` is
`∑ᵢ dᵢ (L x)ᵢ²` with `L` injective, then `t < μ_l` for every `l` below the number of positive
`dᵢ`. -/
theorem lt_sortedEigenvalues_of_sumSq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (t : ℝ) (d : Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hL : Function.Injective L)
    (hq : ∀ x, quadForm (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) x = ∑ i, d i * (L x i) ^ 2)
    (l : Fin n) (hl : l.val < (Finset.univ.filter fun i => 0 < d i).card) :
    t < sortedEigenvalues hA l := by
  set s := Finset.univ.filter fun i => 0 < d i
  obtain ⟨V, hV, hVs⟩ := exists_pullback_coordSubspace L hL s
  obtain ⟨W, hWV, hW⟩ := exists_submodule_le_finrank_eq (𝕜 := ℝ) (W := V) (m := l.val + 1)
    (by rw [hV]; omega)
  obtain ⟨x, hxW, hx1, hxle⟩ := exists_unit_le_of_submodule
    (_root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace_fin l.isLt W hW
  refine lt_of_lt_of_le ?_ hxle
  have hxV := hWV hxW
  set y := L (fun j => x j) with hy
  have hy0 : ∀ i, i ∉ s → y i = 0 := hVs x hxV
  have hx0 : (fun j => x j) ≠ 0 := by
    intro h
    have : x = 0 := by ext j; exact congrFun h j
    rw [this, norm_zero] at hx1
    exact zero_ne_one hx1
  have hyne : y ≠ 0 := fun h => hx0 (hL (by rw [← hy, h, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hyne (funext h)
  have his : i ∈ s := by by_contra h; exact hi (hy0 i h)
  have hpos : 0 < ∑ j, d j * y j ^ 2 := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j ∈ s
      · exact mul_nonneg (Finset.mem_filter.mp hj).2.le (sq_nonneg _)
      · rw [hy0 j hj]; simp
    · exact mul_pos (Finset.mem_filter.mp his).2 (by positivity)
  have hnorm : ∑ j, x j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx1, one_pow]
  have h := hq (fun j => x j)
  rw [quadForm_sub_smul_one, hnorm] at h
  rw [rayleighForm_toEuclideanLin]
  linarith

/-- **Upper bound from non-positive pivots.** If the quadratic form of `A - t I` is
`∑ᵢ dᵢ (L x)ᵢ²` with `L` injective, then `μ_l ≤ t` for every `l` at or above the number of
positive `dᵢ`. -/
theorem sortedEigenvalues_le_of_sumSq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (t : ℝ) (d : Fin n → ℝ) (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hL : Function.Injective L)
    (hq : ∀ x, quadForm (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) x = ∑ i, d i * (L x i) ^ 2)
    (l : Fin n) (hl : (Finset.univ.filter fun i => 0 < d i).card ≤ l.val) :
    sortedEigenvalues hA l ≤ t := by
  set s := Finset.univ.filter fun i => 0 < d i
  obtain ⟨V, hV, hVs⟩ := exists_pullback_coordSubspace L hL sᶜ
  have hcard : sᶜ.card = n - s.card := by rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨W, hWV, hW⟩ := exists_submodule_le_finrank_eq (𝕜 := ℝ) (W := V) (m := n - l.val)
    (by rw [hV, hcard]; omega)
  obtain ⟨x, hxW, hx1, hxge⟩ := exists_unit_ge_of_submodule
    (_root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace_fin l.isLt W hW
  refine le_trans hxge ?_
  have hy0 : ∀ i, i ∈ s → L (fun j => x j) i = 0 := fun i hi =>
    hVs x (hWV hxW) i (by simpa using hi)
  have hnp : ∑ j, d j * L (fun j => x j) j ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : j ∈ s
    · rw [hy0 j hj]; simp
    · have : d j ≤ 0 := by simpa [s] using hj
      exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
  have hnorm : ∑ j, x j ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx1, one_pow]
  have h := hq (fun j => x j)
  rw [quadForm_sub_smul_one, hnorm] at h
  rw [rayleighForm_toEuclideanLin]
  linarith

/-- **Gershgorin bound.** If every absolute row sum of the real symmetric matrix `A` is at most
`g`, every eigenvalue satisfies `|μ_l| ≤ g`. -/
theorem abs_sortedEigenvalues_le_of_rowSum_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (g : ℝ) (hg : ∀ i, ∑ j, |A i j| ≤ g) (l : Fin n) :
    |sortedEigenvalues hA l| ≤ g := by
  set hT := _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set v := hT.eigenvectorBasis finrank_euclideanSpace_fin l
  have hv := hT.apply_eigenvectorBasis finrank_euclideanSpace_fin l
  have hv1 : ‖v‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace_fin).orthonormal.1 l
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨l, Finset.mem_univ l⟩
  have hvi : 0 < |v i| := by
    by_contra h
    push Not at h
    have h0 : ∀ j, v j = 0 := fun j => abs_nonpos_iff.mp ((hi j (Finset.mem_univ j)).trans h)
    have : v = 0 := by ext j; exact h0 j
    rw [this, norm_zero] at hv1
    exact zero_ne_one hv1
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) hv
  simp only [toEuclideanLin_apply_coord, PiLp.smul_apply, RCLike.ofReal_real_eq_id, id,
    smul_eq_mul] at hcoord
  have hle : |sortedEigenvalues hA l| * |v i| ≤ g * |v i| := by
    calc |sortedEigenvalues hA l| * |v i| = |∑ j, A i j * v j| := by
          rw [← abs_mul, hcoord]; rfl
      _ ≤ ∑ j, |A i j| * |v j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j, |A i j| * |v i| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j))
            (abs_nonneg _)
      _ = (∑ j, |A i j|) * |v i| := by rw [Finset.sum_mul]
      _ ≤ g * |v i| := mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
  exact le_of_mul_le_mul_right hle hvi

end Inertia

/-! ## Rational elimination bounds real eigenvalues -/

section Rational

variable {n : ℕ}

theorem map_sub_smul_one_ratCast (B : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) :
    (B - t • (1 : Matrix (Fin n) (Fin n) ℚ)).map (Rat.castHom ℝ)
      = B.map (Rat.castHom ℝ) - (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem exists_sumSq_of_ldlPivots (B : Matrix (Fin n) (Fin n) ℚ) (hB : ∀ i j, B i j = B j i)
    (t : ℚ) {d : Fin n → ℚ} (h : ldlPivots (B - t • (1 : Matrix (Fin n) (Fin n) ℚ)) = some d) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), Function.Injective L ∧
      ∀ x, quadForm (B.map (Rat.castHom ℝ) - (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) x
        = ∑ i, ((d i : ℚ) : ℝ) * (L x i) ^ 2 := by
  have hm := ldlPivots_map (Rat.castHom ℝ) (B - t • (1 : Matrix (Fin n) (Fin n) ℚ))
  rw [h, map_sub_smul_one_ratCast, Option.map_some] at hm
  have hsym : ∀ i j, (B.map (Rat.castHom ℝ) - (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j
      = (B.map (Rat.castHom ℝ) - (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) j i := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      hB i j, eq_comm (a := i)]
  obtain ⟨L, hL, hq⟩ := ldlPivots_sound _ hsym hm
  exact ⟨L, hL, fun x => by rw [hq x]; rfl⟩

/-- **Positive pivots give lower bounds.** If symmetric elimination of `B - t I` (rational `B`,
`t`) succeeds with `p` positive pivots, the `l`-th largest eigenvalue of `B` exceeds `t` for every
`l < p`. -/
theorem lt_sortedEigenvalues_of_ldlPivots (B : Matrix (Fin n) (Fin n) ℚ)
    (hB : ∀ i j, B i j = B j i) (hA : (B.map (Rat.castHom ℝ)).IsHermitian) (t : ℚ)
    {d : Fin n → ℚ} (h : ldlPivots (B - t • (1 : Matrix (Fin n) (Fin n) ℚ)) = some d)
    (l : Fin n) (hl : l.val < (Finset.univ.filter fun i => 0 < d i).card) :
    (t : ℝ) < sortedEigenvalues hA l := by
  obtain ⟨L, hL, hq⟩ := exists_sumSq_of_ldlPivots B hB t h
  refine lt_sortedEigenvalues_of_sumSq hA (t : ℝ) (fun i => ((d i : ℚ) : ℝ)) L hL hq l ?_
  simpa only [Rat.cast_pos] using hl

/-- **Non-positive pivots give upper bounds.** If symmetric elimination of `B - t I` succeeds
with `p` positive pivots, the `l`-th largest eigenvalue of `B` is at most `t` for every
`l ≥ p`. -/
theorem sortedEigenvalues_le_of_ldlPivots (B : Matrix (Fin n) (Fin n) ℚ)
    (hB : ∀ i j, B i j = B j i) (hA : (B.map (Rat.castHom ℝ)).IsHermitian) (t : ℚ)
    {d : Fin n → ℚ} (h : ldlPivots (B - t • (1 : Matrix (Fin n) (Fin n) ℚ)) = some d)
    (l : Fin n) (hl : (Finset.univ.filter fun i => 0 < d i).card ≤ l.val) :
    sortedEigenvalues hA l ≤ (t : ℝ) := by
  obtain ⟨L, hL, hq⟩ := exists_sumSq_of_ldlPivots B hB t h
  refine sortedEigenvalues_le_of_sumSq hA (t : ℝ) (fun i => ((d i : ℚ) : ℝ)) L hL hq l ?_
  simpa only [Rat.cast_pos] using hl

end Rational

end MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia
