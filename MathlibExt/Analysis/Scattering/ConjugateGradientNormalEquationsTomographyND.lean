/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
import Mathlib.Algebra.Order.Star.Real

/-!
# Conjugate gradients on the normal equations (CGLS / CGNE) for discretised tomography

A discretised linear(ised) tomography problem in any dimension is a real matrix
`A : Matrix (Fin m) (Fin n) ℝ` (`m` measurements, `n` unknowns, e.g. the Born forward matrix on a
voxel grid) and data `y`. This file treats the two classical Krylov solvers built from the
normal equations, on top of the Hestenes–Stiefel iteration and the Chebyshev bound of
`MathlibExt.LinearAlgebra.Matrix.ConjugateGradient` (which handles a single SPD matrix):

* **CGLS / CGNR** (`cgls`): conjugate gradients on `Aᵀ A x = Aᵀ y`. For injective `A` the normal
  matrix is positive definite (`posDef_normal`), its energy norm is the data-space norm
  `‖v‖_{AᵀA} = ‖A v‖` (`energyNorm_normal`), and the Pythagoras identity
  `‖y - A x‖² = ‖y - A x†‖² + ‖A (x - x†)‖²` (`resid_sq_eq`) turns energy optimality into
  **residual optimality over `x₀ + 𝒦_k(AᵀA, Aᵀ(y - A x₀))`** (`cgls_resid_le`); the residual is
  nonincreasing (`cgls_resid_antitone`).
* **Chebyshev bound with `κ(A)`, not `κ(A)²`.** If the squared singular values (the eigenvalues
  of `AᵀA`) lie in `[σ₋², σ₊²]`, then
  `‖A (x_k - x†)‖ ≤ 2 ((σ₊/σ₋ - 1)/(σ₊/σ₋ + 1))^k ‖A (x₀ - x†)‖` (`cgls_error_le_sv`).
* **Finite termination.** For injective `A` and `n ≤ k`, `x_k = x† = (AᵀA)⁻¹ Aᵀ y` exactly
  (`cgls_eq_lsSol`), via Cayley–Hamilton (`mem_krylov_self_of_posDef`).
* **Never slower than Landweber.** The Landweber iterate `x_{j+1} = x_j + ω Aᵀ(y - A x_j)` stays
  in `x₀ + 𝒦_k` (`landweber_sub_mem_krylov`), so the CGLS residual and error are at most those
  of Landweber at every `k`, for every step size `ω` (`cgls_resid_le_landweber`).
* **Morozov discrepancy stopping under noise.** For consistent exact data `y = A x♮`, noise
  `‖yᵟ - y‖ ≤ δ` and `τ ≥ 1`, the first index `k*` with `‖yᵟ - A x_k‖ ≤ τ δ` exists, satisfies
  `k* ≤ n` (`morozovIndex_le`), every earlier index has residual `> τ δ`, and
  `‖A (x_{k*} - x♮)‖ ≤ (τ + 1) δ` (`morozov_error_le`).
* **CGNE (Craig's method)** (`Craig.cgne`, namespace `Craig`): `x_k = Aᵀ z_k` with `z_k` the CG
  iterate for `A Aᵀ z = y`.
  For `Aᵀ` injective it converges to the minimum-norm solution `x⁺ = Aᵀ (A Aᵀ)⁻¹ y`
  (`A x⁺ = y`, `‖x⁺‖ ≤ ‖x‖` for every solution `x`), is optimal in the plain error norm
  over its Krylov space (`cgne_error_le`), obeys the same `κ(A)` Chebyshev bound
  (`cgne_error_le_sv`) and terminates for `m ≤ k` (`cgne_eq_mnSol`).
* **The `√κ` versus `κ` comparison, as explicit inequalities.** With `κ = κ(AᵀA) ≥ 1`:
  the CG rate `(√κ-1)/(√κ+1)` is at most the Landweber/Richardson rate `(κ-1)/(κ+1)`
  (`cgRate_le_landweberRate`); `k ≥ (√κ+1)/2 · log(2/ε)` iterations make the CG bound
  `2 ρ^k ≤ ε` (`cg_bound_le_of_iterations`), while any `k` with `((κ-1)/(κ+1))^k ≤ ε` has
  `k ≥ (κ-1)/2 · log(1/ε)` (`landweber_iterations_lower`).

## Scope (what is NOT proved here)

* Semi-convergence: no bound of `‖x_{k*} - x♮‖` (in the unknown's own norm) under a source
  condition (Hanke's CGNE regularisation theory) — only the data-space bound
  `‖A (x_{k*} - x♮)‖ ≤ (τ+1)δ`.
* The Landweber comparison is between rates (scalar inequalities) and the pathwise
  domination `CGLS ≤ Landweber`; no proof that Landweber actually attains `(κ-1)/(κ+1)`.
* Exact arithmetic throughout; no rounding analysis.

## References

* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Res. Nat. Bur. Standards 49 (1952), 409–436 (CGLS is their Section 10 variant).
* E. J. Craig, *The N-step iteration procedures*, J. Math. Phys. 34 (1955), 64–73 (CGNE).
* M. Hanke, *Conjugate Gradient Type Methods for Ill-Posed Problems*, Longman, 1995.
* H. W. Engl, M. Hanke, A. Neubauer, *Regularization of Inverse Problems*, Kluwer, 1996,
  Chapter 7 (CG on the normal equations, discrepancy principle).
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996, Section 7.4.
-/

@[expose] public section

open Matrix Polynomial
open MathlibExt.LinearAlgebra.Matrix.ConjugateGradient

namespace MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND

/-! ### Euclidean norm of coordinate vectors -/

/-- The Euclidean norm `‖v‖₂` of a coordinate vector. -/
noncomputable def eucl {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖

theorem eucl_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ eucl v :=
  norm_nonneg _

theorem eucl_sq {m : ℕ} (v : Fin m → ℝ) : eucl v ^ 2 = v ⬝ᵥ v := by
  rw [eucl, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

theorem eucl_eq_sqrt {m : ℕ} (v : Fin m → ℝ) : eucl v = √(v ⬝ᵥ v) := by
  rw [← eucl_sq, Real.sqrt_sq (eucl_nonneg v)]

theorem eucl_add_le {m : ℕ} (u v : Fin m → ℝ) : eucl (u + v) ≤ eucl u + eucl v := by
  simpa [eucl] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem eucl_sub_comm {m : ℕ} (u v : Fin m → ℝ) : eucl (u - v) = eucl (v - u) := by
  simpa [eucl] using norm_sub_rev (WithLp.toLp 2 u) (WithLp.toLp 2 v)

theorem eucl_eq_zero {m : ℕ} {v : Fin m → ℝ} : eucl v = 0 ↔ v = 0 := by
  simp [eucl]

/-! ### The normal matrix -/

variable {m n : ℕ}

theorem dotProduct_normal (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The energy norm of the normal matrix is the data-space norm: `‖v‖_{AᵀA} = ‖A v‖`. -/
theorem energyNorm_normal (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    energyNorm (Aᵀ * A) v = eucl (A *ᵥ v) := by
  rw [energyNorm, dotProduct_normal, eucl_eq_sqrt]

/-- For injective `A` the normal matrix `AᵀA` is positive definite. -/
theorem posDef_normal {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec) :
    (Aᵀ * A).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self A hA

theorem normal_rhs_sub (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    Aᵀ *ᵥ y - (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ (y - A *ᵥ x) := by
  rw [mulVec_sub, mulVec_mulVec]

/-- The least-squares solution `x† = (AᵀA)⁻¹ Aᵀ y`. -/
noncomputable def lsSol (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y)

theorem normal_lsSol {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (y : Fin m → ℝ) : (Aᵀ * A) *ᵥ lsSol A y = Aᵀ *ᵥ y := by
  have hdet : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.2 (posDef_normal hA).det_pos.ne'
  rw [lsSol, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- **Pythagoras for least squares**: if `x†` solves the normal equations then
`‖y - A x‖² = ‖y - A x†‖² + ‖A (x - x†)‖²`. -/
theorem resid_sq_eq {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {xs : Fin n → ℝ}
    (hxs : (Aᵀ * A) *ᵥ xs = Aᵀ *ᵥ y) (x : Fin n → ℝ) :
    eucl (y - A *ᵥ x) ^ 2 = eucl (y - A *ᵥ xs) ^ 2 + eucl (A *ᵥ (x - xs)) ^ 2 := by
  have horth : (y - A *ᵥ xs) ⬝ᵥ (A *ᵥ (x - xs)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← normal_rhs_sub, hxs, sub_self, zero_dotProduct]
  have hsplit : y - A *ᵥ x = (y - A *ᵥ xs) - A *ᵥ (x - xs) := by
    rw [mulVec_sub]; abel
  rw [eucl_sq, eucl_sq, eucl_sq, hsplit]
  generalize y - A *ᵥ xs = u at horth ⊢
  generalize A *ᵥ (x - xs) = w at horth ⊢
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w u, horth]
  ring

/-- The least-squares solution minimises the residual. -/
theorem lsSol_resid_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : eucl (y - A *ᵥ lsSol A y) ≤ eucl (y - A *ᵥ x) := by
  rw [← pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero,
    resid_sq_eq (normal_lsSol hA y) x]
  nlinarith [sq_nonneg (eucl (A *ᵥ (x - lsSol A y)))]

/-! ### Krylov spaces -/

theorem krylov_mono {N : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ} {k l : ℕ} (h : k ≤ l) :
    krylov N r k ≤ krylov N r l := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, by omega⟩, rfl⟩

theorem self_mem_krylov (N : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (k : ℕ) :
    r ∈ krylov N r (k + 1) :=
  Submodule.subset_span ⟨⟨0, by omega⟩, by simp⟩

theorem mulVec_mem_krylov' {N : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℝ} {k : ℕ}
    {v : Fin n → ℝ} (hv : v ∈ krylov N r k) : N *ᵥ v ∈ krylov N r (k + 1) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine Submodule.subset_span ⟨⟨i + 1, by omega⟩, ?_⟩
    simp only [mulVec_mulVec, pow_succ']
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mulVec_smul]; exact Submodule.smul_mem _ a hx

/-- `p(N) r ∈ 𝒦_k(N, r)` whenever `deg p < k`. -/
theorem aeval_mulVec_mem_krylov (N : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) {k : ℕ}
    {p : ℝ[X]} (hp : p.natDegree < k) : aeval N p *ᵥ r ∈ krylov N r k := by
  rw [aeval_eq_sum_range' hp, sum_mulVec]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)

/-- **Cayley–Hamilton in Krylov form**: for an invertible (here positive definite) `N`,
`v ∈ 𝒦_n(N, N v)`; equivalently `N⁻¹ b` is a polynomial of degree `< n` in `N` applied to `b`. -/
theorem mem_krylov_self_of_posDef {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (v : Fin n → ℝ) : v ∈ krylov N (N *ᵥ v) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _
  set χ := N.charpoly
  have hc0 : χ.coeff 0 ≠ 0 := by
    intro h
    have := N.det_eq_sign_charpoly_coeff
    rw [h, mul_zero] at this
    exact hN.det_pos.ne' this
  have hCH : aeval N (divX χ) * N + algebraMap ℝ _ (χ.coeff 0) = 0 := by
    have h : aeval N χ = 0 := N.aeval_self_charpoly
    rw [← divX_mul_X_add χ] at h
    simpa [map_add, map_mul, aeval_X, aeval_C] using h
  have hv : aeval N (divX χ) *ᵥ (N *ᵥ v) + χ.coeff 0 • v = 0 := by
    have := congrArg (· *ᵥ v) hCH
    simpa [add_mulVec, mulVec_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec]
      using this
  have hdeg : (divX χ).natDegree < n := by
    rw [natDegree_divX_eq_natDegree_tsub_one, charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  have hmem := Submodule.smul_mem _ (-(χ.coeff 0)⁻¹)
    (aeval_mulVec_mem_krylov N (N *ᵥ v) hdeg)
  have heq : v = -(χ.coeff 0)⁻¹ • (aeval N (divX χ) *ᵥ (N *ᵥ v)) := by
    rw [eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
  rwa [← heq] at hmem

/-! ### CGLS: conjugate gradients on `AᵀA x = Aᵀ y` -/

/-- The `k`-th CGLS (CGNR) iterate from `x₀`: Hestenes–Stiefel CG on `AᵀA x = Aᵀ y`. -/
noncomputable def cgls (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) : Fin n → ℝ :=
  (iterate (Aᵀ * A) (Aᵀ *ᵥ y) x₀ k).x

theorem cgls_sub_mem_krylov (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (x₀ : Fin n → ℝ)
    (k : ℕ) : cgls A y x₀ k - x₀ ∈ krylov (Aᵀ * A) (Aᵀ *ᵥ (y - A *ᵥ x₀)) k := by
  rw [← normal_rhs_sub]; exact iterate_x_sub_mem_krylov _ _ _ k

/-- **CGLS minimises the data-space error over its Krylov space**:
`‖A (x_k - x†)‖ ≤ ‖A (x₀ + z - x†)‖` for every `z ∈ 𝒦_k(AᵀA, Aᵀ(y - A x₀))`. -/
theorem cgls_error_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {y : Fin m → ℝ} {xs : Fin n → ℝ} (hxs : (Aᵀ * A) *ᵥ xs = Aᵀ *ᵥ y) (x₀ : Fin n → ℝ) (k : ℕ)
    {z : Fin n → ℝ} (hz : z ∈ krylov (Aᵀ * A) (Aᵀ *ᵥ (y - A *ᵥ x₀)) k) :
    eucl (A *ᵥ (cgls A y x₀ k - xs)) ≤ eucl (A *ᵥ (x₀ + z - xs)) := by
  rw [← normal_rhs_sub] at hz
  have h := energyNorm_iterate_le (posDef_normal hA) hxs x₀ k hz
  rwa [energyNorm_normal, energyNorm_normal] at h

/-- **CGLS minimises the residual `‖y - A x‖` over `x₀ + 𝒦_k(AᵀA, Aᵀ(y - A x₀))`.** -/
theorem cgls_resid_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (y : Fin m → ℝ) (x₀ : Fin n → ℝ) (k : ℕ) {z : Fin n → ℝ}
    (hz : z ∈ krylov (Aᵀ * A) (Aᵀ *ᵥ (y - A *ᵥ x₀)) k) :
    eucl (y - A *ᵥ cgls A y x₀ k) ≤ eucl (y - A *ᵥ (x₀ + z)) := by
  have hxs := normal_lsSol hA y
  have h := cgls_error_le hA hxs x₀ k hz
  rw [← pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero,
    resid_sq_eq hxs (cgls A y x₀ k), resid_sq_eq hxs (x₀ + z)]
  have h2 := pow_le_pow_left₀ (eucl_nonneg _) h 2
  linarith

/-- The CGLS residual is nonincreasing. -/
theorem cgls_resid_succ_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (y : Fin m → ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    eucl (y - A *ᵥ cgls A y x₀ (k + 1)) ≤ eucl (y - A *ᵥ cgls A y x₀ k) := by
  have h := cgls_resid_le hA y x₀ (k + 1)
    (krylov_mono (Nat.le_succ k) (cgls_sub_mem_krylov A y x₀ k))
  rwa [add_sub_cancel] at h

theorem cgls_resid_antitone {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (y : Fin m → ℝ) (x₀ : Fin n → ℝ) :
    Antitone fun k => eucl (y - A *ᵥ cgls A y x₀ k) :=
  antitone_nat_of_succ_le (cgls_resid_succ_le hA y x₀)

/-- **Chebyshev bound for CGLS** in terms of eigenvalue bounds `[a, c]` of `AᵀA`. -/
theorem cgls_error_le_chebyshev {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {a c : ℝ} (ha : 0 < a)
    (hlow : ∀ i, a ≤ (posDef_normal hA).isHermitian.eigenvalues i)
    (hup : ∀ i, (posDef_normal hA).isHermitian.eigenvalues i ≤ c)
    {y : Fin m → ℝ} {xs : Fin n → ℝ} (hxs : (Aᵀ * A) *ᵥ xs = Aᵀ *ᵥ y) (x₀ : Fin n → ℝ)
    (k : ℕ) :
    eucl (A *ᵥ (cgls A y x₀ k - xs)) ≤
      2 * ((√(c / a) - 1) / (√(c / a) + 1)) ^ k * eucl (A *ᵥ (x₀ - xs)) := by
  have h := energyNorm_iterate_sub_le (posDef_normal hA) ha hlow hup hxs x₀ k
  rwa [energyNorm_normal, energyNorm_normal] at h

theorem sqrt_sq_div_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : √(t ^ 2 / s ^ 2) = t / s := by
  rw [← div_pow, Real.sqrt_sq (div_nonneg ht hs)]

/-- **Chebyshev bound for CGLS with the condition number of `A` (not of `AᵀA`)**: if the
squared singular values lie in `[σ₋², σ₊²]`, the contraction factor is
`(σ₊/σ₋ - 1)/(σ₊/σ₋ + 1)`. -/
theorem cgls_error_le_sv {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {sl su : ℝ} (hsl : 0 < sl) (hsu : 0 ≤ su)
    (hlow : ∀ i, sl ^ 2 ≤ (posDef_normal hA).isHermitian.eigenvalues i)
    (hup : ∀ i, (posDef_normal hA).isHermitian.eigenvalues i ≤ su ^ 2)
    {y : Fin m → ℝ} {xs : Fin n → ℝ} (hxs : (Aᵀ * A) *ᵥ xs = Aᵀ *ᵥ y) (x₀ : Fin n → ℝ)
    (k : ℕ) :
    eucl (A *ᵥ (cgls A y x₀ k - xs)) ≤
      2 * ((su / sl - 1) / (su / sl + 1)) ^ k * eucl (A *ᵥ (x₀ - xs)) := by
  have h := cgls_error_le_chebyshev hA (pow_pos hsl 2) hlow hup hxs x₀ k
  rwa [sqrt_sq_div_sq hsl.le hsu] at h

/-- The CGLS residual approaches the least-squares residual at the Chebyshev rate:
`‖y - A x_k‖² ≤ ‖y - A x†‖² + (2 ρ^k ‖A (x₀ - x†)‖)²`. -/
theorem cgls_resid_sq_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {sl su : ℝ} (hsl : 0 < sl) (hsu : 0 ≤ su)
    (hlow : ∀ i, sl ^ 2 ≤ (posDef_normal hA).isHermitian.eigenvalues i)
    (hup : ∀ i, (posDef_normal hA).isHermitian.eigenvalues i ≤ su ^ 2)
    (y : Fin m → ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    eucl (y - A *ᵥ cgls A y x₀ k) ^ 2 ≤ eucl (y - A *ᵥ lsSol A y) ^ 2 +
      (2 * ((su / sl - 1) / (su / sl + 1)) ^ k * eucl (A *ᵥ (x₀ - lsSol A y))) ^ 2 := by
  have hxs := normal_lsSol hA y
  rw [resid_sq_eq hxs]
  have h := pow_le_pow_left₀ (eucl_nonneg _) (cgls_error_le_sv hA hsl hsu hlow hup hxs x₀ k) 2
  linarith

/-- **Finite termination of CGLS**: for injective `A`, after `n` steps (`n` = number of
unknowns) the iterate is exactly the least-squares solution. -/
theorem cgls_eq_lsSol {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    (y : Fin m → ℝ) (x₀ : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) : cgls A y x₀ k = lsSol A y := by
  have hxs := normal_lsSol hA y
  have hz : lsSol A y - x₀ ∈ krylov (Aᵀ * A) (Aᵀ *ᵥ (y - A *ᵥ x₀)) k := by
    refine krylov_mono hk ?_
    have h := mem_krylov_self_of_posDef (posDef_normal hA) (lsSol A y - x₀)
    rwa [mulVec_sub, hxs, normal_rhs_sub] at h
  have h := cgls_error_le hA hxs x₀ k hz
  rw [add_sub_cancel, sub_self, mulVec_zero, (eucl_eq_zero).2 rfl] at h
  have h0 : A *ᵥ (cgls A y x₀ k - lsSol A y) = 0 :=
    eucl_eq_zero.1 (le_antisymm h (eucl_nonneg _))
  have := hA (h0.trans (mulVec_zero A).symm)
  exact sub_eq_zero.1 this

/-! ### Landweber is dominated by CGLS -/

/-- The Landweber iteration `x_{j+1} = x_j + ω Aᵀ (y - A x_j)` from `x₀`. -/
noncomputable def landweber (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ω : ℝ)
    (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => landweber A y ω x₀ k + ω • (Aᵀ *ᵥ (y - A *ᵥ landweber A y ω x₀ k))

theorem landweber_sub_mem_krylov (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ω : ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    landweber A y ω x₀ k - x₀ ∈ krylov (Aᵀ * A) (Aᵀ *ᵥ (y - A *ᵥ x₀)) k := by
  induction k with
  | zero => simp [landweber]
  | succ k ih =>
    set w := landweber A y ω x₀ k - x₀
    have hstep : landweber A y ω x₀ (k + 1) - x₀ =
        w + ω • (Aᵀ *ᵥ (y - A *ᵥ x₀) - (Aᵀ * A) *ᵥ w) := by
      simp only [landweber, w, mulVec_sub, ← mulVec_mulVec]
      abel_nf
    rw [hstep]
    refine Submodule.add_mem _ (krylov_mono (Nat.le_succ k) ih) (Submodule.smul_mem _ _ ?_)
    exact Submodule.sub_mem _ (self_mem_krylov _ _ k) (mulVec_mem_krylov' ih)

/-- **CGLS is never slower than Landweber**: for every step size `ω` and every `k`, the CGLS
residual is at most the Landweber residual. -/
theorem cgls_resid_le_landweber {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (y : Fin m → ℝ) (ω : ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    eucl (y - A *ᵥ cgls A y x₀ k) ≤ eucl (y - A *ᵥ landweber A y ω x₀ k) := by
  have h := cgls_resid_le hA y x₀ k (landweber_sub_mem_krylov A y ω x₀ k)
  rwa [add_sub_cancel] at h

/-- The same domination in the data-space error `‖A (x - x†)‖`. -/
theorem cgls_error_le_landweber {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {y : Fin m → ℝ} {xs : Fin n → ℝ}
    (hxs : (Aᵀ * A) *ᵥ xs = Aᵀ *ᵥ y) (ω : ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    eucl (A *ᵥ (cgls A y x₀ k - xs)) ≤ eucl (A *ᵥ (landweber A y ω x₀ k - xs)) := by
  have h := cgls_error_le hA hxs x₀ k (landweber_sub_mem_krylov A y ω x₀ k)
  rwa [add_sub_cancel] at h

/-! ### Morozov's discrepancy principle -/

/-- The discrepancy stopping index: the first `k` with `‖yᵟ - A x_k‖ ≤ τ δ`. -/
noncomputable def morozovIndex (A : Matrix (Fin m) (Fin n) ℝ) (yδ : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (τ δ : ℝ) : ℕ :=
  sInf {k | eucl (yδ - A *ᵥ cgls A yδ x₀ k) ≤ τ * δ}

/-- With consistent exact data and `τ ≥ 1`, the discrepancy is met by step `n`. -/
theorem resid_le_at_dim {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {y yδ : Fin m → ℝ} {xn : Fin n → ℝ} (hy : A *ᵥ xn = y) {δ τ : ℝ}
    (hδ : eucl (yδ - y) ≤ δ) (hτ : 1 ≤ τ) (x₀ : Fin n → ℝ) :
    eucl (yδ - A *ᵥ cgls A yδ x₀ n) ≤ τ * δ := by
  have hδ0 : 0 ≤ δ := (eucl_nonneg _).trans hδ
  rw [cgls_eq_lsSol hA yδ x₀ le_rfl]
  calc eucl (yδ - A *ᵥ lsSol A yδ) ≤ eucl (yδ - A *ᵥ xn) := lsSol_resid_le hA yδ xn
    _ ≤ δ := by rwa [hy]
    _ ≤ τ * δ := le_mul_of_one_le_left hδ0 hτ

theorem morozovIndex_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {y yδ : Fin m → ℝ} {xn : Fin n → ℝ} (hy : A *ᵥ xn = y) {δ τ : ℝ}
    (hδ : eucl (yδ - y) ≤ δ) (hτ : 1 ≤ τ) (x₀ : Fin n → ℝ) :
    morozovIndex A yδ x₀ τ δ ≤ n :=
  Nat.sInf_le (resid_le_at_dim hA hy hδ hτ x₀)

theorem resid_morozovIndex_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {y yδ : Fin m → ℝ} {xn : Fin n → ℝ} (hy : A *ᵥ xn = y) {δ τ : ℝ}
    (hδ : eucl (yδ - y) ≤ δ) (hτ : 1 ≤ τ) (x₀ : Fin n → ℝ) :
    eucl (yδ - A *ᵥ cgls A yδ x₀ (morozovIndex A yδ x₀ τ δ)) ≤ τ * δ :=
  Nat.sInf_mem (s := {k | eucl (yδ - A *ᵥ cgls A yδ x₀ k) ≤ τ * δ})
    ⟨n, resid_le_at_dim hA hy hδ hτ x₀⟩

/-- Before the discrepancy index the residual is still above `τ δ`. -/
theorem lt_resid_of_lt_morozovIndex {A : Matrix (Fin m) (Fin n) ℝ} {yδ : Fin m → ℝ}
    {x₀ : Fin n → ℝ} {τ δ : ℝ} {j : ℕ} (hj : j < morozovIndex A yδ x₀ τ δ) :
    τ * δ < eucl (yδ - A *ᵥ cgls A yδ x₀ j) :=
  lt_of_not_ge (Nat.notMem_of_lt_sInf hj)

/-- **Data-space accuracy at the discrepancy index**: `‖A (x_{k*} - x♮)‖ ≤ (τ + 1) δ`. -/
theorem morozov_error_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {y yδ : Fin m → ℝ} {xn : Fin n → ℝ} (hy : A *ᵥ xn = y) {δ τ : ℝ}
    (hδ : eucl (yδ - y) ≤ δ) (hτ : 1 ≤ τ) (x₀ : Fin n → ℝ) :
    eucl (A *ᵥ (cgls A yδ x₀ (morozovIndex A yδ x₀ τ δ) - xn)) ≤ (τ + 1) * δ := by
  set x := cgls A yδ x₀ (morozovIndex A yδ x₀ τ δ)
  have hsplit : A *ᵥ (x - xn) = (A *ᵥ x - yδ) + (yδ - y) := by
    rw [mulVec_sub, hy]; abel
  rw [hsplit]
  calc eucl ((A *ᵥ x - yδ) + (yδ - y)) ≤ eucl (A *ᵥ x - yδ) + eucl (yδ - y) := eucl_add_le _ _
    _ ≤ τ * δ + δ := by
        rw [eucl_sub_comm]
        exact add_le_add (resid_morozovIndex_le hA hy hδ hτ x₀) hδ
    _ = (τ + 1) * δ := by ring

/-! ### CGNE (Craig's method) -/

namespace Craig

/-- The `k`-th CGNE (Craig) iterate: `x_k = Aᵀ z_k` with `z_k` the CG iterate for
`A Aᵀ z = y` from `z₀`. -/
noncomputable def cgne (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (z₀ : Fin m → ℝ)
    (k : ℕ) : Fin n → ℝ :=
  Aᵀ *ᵥ (iterate (A * Aᵀ) y z₀ k).x

/-- The minimum-norm solution `x⁺ = Aᵀ (A Aᵀ)⁻¹ y`. -/
noncomputable def mnSol (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Fin n → ℝ :=
  Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y)

theorem posDef_gram {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    (A * Aᵀ).PosDef := by
  simpa using posDef_normal hA

theorem gram_inv_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (y : Fin m → ℝ) : (A * Aᵀ) *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y) = y := by
  have hdet : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.2 (posDef_gram hA).det_pos.ne'
  rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- `x⁺` solves `A x = y`. -/
theorem mulVec_mnSol {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (y : Fin m → ℝ) : A *ᵥ mnSol A y = y := by
  rw [mnSol, mulVec_mulVec, gram_inv_mulVec hA]

/-- `x⁺` has the least norm among all solutions of `A x = y`. -/
theorem mnSol_norm_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {y : Fin m → ℝ} {x : Fin n → ℝ} (hx : A *ᵥ x = y) : eucl (mnSol A y) ≤ eucl x := by
  set u := (A * Aᵀ)⁻¹ *ᵥ y
  have horth : (Aᵀ *ᵥ u) ⬝ᵥ (x - Aᵀ *ᵥ u) = 0 := by
    rw [show (Aᵀ *ᵥ u) ⬝ᵥ (x - Aᵀ *ᵥ u) = u ⬝ᵥ (A *ᵥ (x - Aᵀ *ᵥ u)) by
      rw [dotProduct_mulVec, ← mulVec_transpose], mulVec_sub, hx, mulVec_mulVec,
      gram_inv_mulVec hA, sub_self, dotProduct_zero]
  rw [← pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero, eucl_sq, eucl_sq]
  change (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) ≤ x ⬝ᵥ x
  generalize Aᵀ *ᵥ u = p at horth ⊢
  obtain ⟨w, rfl⟩ : ∃ w, x = p + w := ⟨x - p, by abel⟩
  rw [add_sub_cancel_left] at horth
  have hnn : 0 ≤ w ⬝ᵥ w := by rw [← eucl_sq]; positivity
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm w p, horth]
  linarith

/-- The energy norm of the Gram matrix `A Aᵀ` is `‖Aᵀ v‖`. -/
theorem energyNorm_gram (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) :
    energyNorm (A * Aᵀ) v = eucl (Aᵀ *ᵥ v) := by
  simpa using energyNorm_normal Aᵀ v

/-- **CGNE minimises the plain error `‖x - x⁺‖`** over `Aᵀ(z₀ + 𝒦_k(A Aᵀ, y - A Aᵀ z₀))`. -/
theorem cgne_error_le {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (y z₀ : Fin m → ℝ) (k : ℕ) {z : Fin m → ℝ}
    (hz : z ∈ krylov (A * Aᵀ) (y - (A * Aᵀ) *ᵥ z₀) k) :
    eucl (cgne A y z₀ k - mnSol A y) ≤ eucl (Aᵀ *ᵥ (z₀ + z) - mnSol A y) := by
  have h := energyNorm_iterate_le (posDef_gram hA) (gram_inv_mulVec hA y) z₀ k hz
  rw [energyNorm_gram, energyNorm_gram] at h
  simpa only [cgne, mnSol, mulVec_sub] using h

/-- **Chebyshev bound for CGNE** with the condition number of `A`: if the eigenvalues of
`A Aᵀ` lie in `[σ₋², σ₊²]`, `‖x_k - x⁺‖ ≤ 2 ((σ₊/σ₋ - 1)/(σ₊/σ₋ + 1))^k ‖Aᵀ z₀ - x⁺‖`. -/
theorem cgne_error_le_sv {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec)
    {sl su : ℝ} (hsl : 0 < sl) (hsu : 0 ≤ su)
    (hlow : ∀ i, sl ^ 2 ≤ (posDef_gram hA).isHermitian.eigenvalues i)
    (hup : ∀ i, (posDef_gram hA).isHermitian.eigenvalues i ≤ su ^ 2)
    (y z₀ : Fin m → ℝ) (k : ℕ) :
    eucl (cgne A y z₀ k - mnSol A y) ≤
      2 * ((su / sl - 1) / (su / sl + 1)) ^ k * eucl (Aᵀ *ᵥ z₀ - mnSol A y) := by
  have h := energyNorm_iterate_sub_le (posDef_gram hA) (pow_pos hsl 2) hlow hup
    (gram_inv_mulVec hA y) z₀ k
  rw [energyNorm_gram, energyNorm_gram, sqrt_sq_div_sq hsl.le hsu] at h
  simpa only [cgne, mnSol, mulVec_sub] using h

/-- **Finite termination of CGNE**: for `m ≤ k`, `x_k = x⁺` exactly. -/
theorem cgne_eq_mnSol {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec)
    (y z₀ : Fin m → ℝ) {k : ℕ} (hk : m ≤ k) : cgne A y z₀ k = mnSol A y := by
  set zs := (A * Aᵀ)⁻¹ *ᵥ y
  have hz : zs - z₀ ∈ krylov (A * Aᵀ) (y - (A * Aᵀ) *ᵥ z₀) k := by
    refine krylov_mono hk ?_
    have h := mem_krylov_self_of_posDef (posDef_gram hA) (zs - z₀)
    rwa [mulVec_sub, gram_inv_mulVec hA] at h
  have h := cgne_error_le hA y z₀ k hz
  rw [add_sub_cancel, mnSol, sub_self, (eucl_eq_zero).2 rfl] at h
  exact sub_eq_zero.1 (eucl_eq_zero.1 (le_antisymm h (eucl_nonneg _)))

end Craig

/-! ### The `√κ` versus `κ` comparison -/

/-- The CG contraction factor `(√κ - 1)/(√κ + 1)` is at most the Landweber/Richardson factor
`(κ - 1)/(κ + 1)` for `κ ≥ 1`. -/
theorem cgRate_le_landweberRate {κ : ℝ} (hκ : 1 ≤ κ) :
    (√κ - 1) / (√κ + 1) ≤ (κ - 1) / (κ + 1) := by
  have hs : 1 ≤ √κ := Real.one_le_sqrt.2 hκ
  have hsq : √κ ^ 2 = κ := Real.sq_sqrt (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hs)]

theorem cgRate_nonneg {κ : ℝ} (hκ : 1 ≤ κ) : 0 ≤ (√κ - 1) / (√κ + 1) := by
  have hs : 1 ≤ √κ := Real.one_le_sqrt.2 hκ
  exact div_nonneg (by linarith) (by linarith)

/-- **`O(√κ log(1/ε))` iterations suffice for CG**: if `k ≥ (√κ + 1)/2 · log(2/ε)` then the
Chebyshev bound `2 ((√κ - 1)/(√κ + 1))^k` is at most `ε`. -/
theorem cg_bound_le_of_iterations {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) {k : ℕ}
    (hk : (√κ + 1) / 2 * Real.log (2 / ε) ≤ k) :
    2 * ((√κ - 1) / (√κ + 1)) ^ k ≤ ε := by
  have hs : 1 ≤ √κ := Real.one_le_sqrt.2 hκ
  have hs1 : 0 < √κ + 1 := by linarith
  set ρ := (√κ - 1) / (√κ + 1)
  have hρ0 : 0 ≤ ρ := cgRate_nonneg hκ
  have hρ : ρ ≤ Real.exp (-(2 / (√κ + 1))) := by
    have h := Real.add_one_le_exp (-(2 / (√κ + 1)))
    have : ρ = -(2 / (√κ + 1)) + 1 := by
      simp only [ρ]; field_simp; ring
    rw [this]; exact h
  have hpow : ρ ^ k ≤ Real.exp (-(2 / (√κ + 1))) ^ k := pow_le_pow_left₀ hρ0 hρ k
  rw [← Real.exp_nat_mul] at hpow
  have hlog : Real.log (2 / ε) ≤ k * (2 / (√κ + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hs1]; linarith
  have hexp : Real.exp (k * -(2 / (√κ + 1))) ≤ ε / 2 := by
    calc Real.exp (k * -(2 / (√κ + 1))) ≤ Real.exp (-Real.log (2 / ε)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = ε / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- **`Ω(κ log(1/ε))` iterations are needed for the Landweber factor**: if
`((κ - 1)/(κ + 1))^k ≤ ε` then `k ≥ (κ - 1)/2 · log(1/ε)`. -/
theorem landweber_iterations_lower {κ ε : ℝ} (hκ : 1 < κ) {k : ℕ}
    (hk : ((κ - 1) / (κ + 1)) ^ k ≤ ε) : (κ - 1) / 2 * Real.log (1 / ε) ≤ k := by
  have hρ : 0 < (κ - 1) / (κ + 1) := div_pos (by linarith) (by linarith)
  have hl := Real.log_le_log (pow_pos hρ k) hk
  rw [Real.log_pow] at hl
  have hinv : Real.log ((κ - 1) / (κ + 1)) = -Real.log (1 + 2 / (κ - 1)) := by
    rw [← Real.log_inv]; congr 1; field_simp; ring
  have hle : Real.log (1 + 2 / (κ - 1)) ≤ 2 / (κ - 1) := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 2 / (κ - 1)) (by positivity)
    linarith
  rw [hinv] at hl
  rw [one_div, Real.log_inv]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : -Real.log ε ≤ k * Real.log (1 + 2 / (κ - 1)) := by linarith
  have h2 : k * Real.log (1 + 2 / (κ - 1)) ≤ k * (2 / (κ - 1)) := mul_le_mul_of_nonneg_left hle hk0
  have hκ1 : 0 < κ - 1 := by linarith
  have h3 : (κ - 1) / 2 * (k * (2 / (κ - 1))) = k := by field_simp
  nlinarith

/-- **The quadratic speedup for the normal equations**, in terms of `s = κ(A) = σ₊/σ₋ ≥ 1`
(so `κ(AᵀA) = s²`): `k ≥ (s + 1)/2 · log(2/ε)` CGLS steps make the CGLS bound `≤ ε`, while
the Landweber factor `(s² - 1)/(s² + 1)` needs `k ≥ (s² - 1)/2 · log(1/ε)`. -/
theorem quadratic_speedup {s ε : ℝ} (hs : 1 < s) (hε : 0 < ε) :
    (∀ k : ℕ, (s + 1) / 2 * Real.log (2 / ε) ≤ k → 2 * ((s - 1) / (s + 1)) ^ k ≤ ε) ∧
    (∀ k : ℕ, ((s ^ 2 - 1) / (s ^ 2 + 1)) ^ k ≤ ε → (s ^ 2 - 1) / 2 * Real.log (1 / ε) ≤ k) := by
  have hss : √(s ^ 2) = s := Real.sqrt_sq (by linarith)
  have hκ : 1 ≤ s ^ 2 := by nlinarith
  refine ⟨fun k hk => ?_, fun k hk => landweber_iterations_lower (by nlinarith) hk⟩
  have h := cg_bound_le_of_iterations (κ := s ^ 2) hκ hε (k := k) (by rwa [hss])
  rwa [hss] at h

end MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND
