/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import MathlibExt.Analysis.Normed.Operator.Compact.FiniteRange

/-!
# Compactness from uniformly small Hilbert-basis tails

Let `b` be a Hilbert basis of a complex Hilbert space `F` and `T : E →L[ℝ] F` a bounded real-linear
map. If for every `ε > 0` there is a finite set `S` of indices such that every finite sum of
`‖⟪b i, T x⟫‖²` over indices outside `S` is at most `ε² ‖x‖²`, then `T` is a compact operator:
it is the operator-norm limit of the finite-rank maps `x ↦ ∑_{i ∈ S} ⟪b i, T x⟫ b i`.

This is the abstract half of the Fourier proof of Rellich compactness (`DomainRellich3D`).

* `HilbertBasis.norm_sq_eq_tsum`: `‖z‖² = ∑' i, ‖⟪b i, z⟫‖²`.
* `basisProj b S`: the finite projection `y ↦ ∑_{i ∈ S} ⟪b i, y⟫ • b i`, of finite range.
* `isCompactOperator_of_hilbertBasis_tail`: the criterion.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail

section General

variable {ι 𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Parseval for a Hilbert basis, as a real `tsum` of squared coefficient norms. -/
theorem norm_sq_eq_tsum (b : HilbertBasis ι 𝕜 F) (z : F) :
    ‖z‖ ^ 2 = ∑' i, ‖⟪b i, z⟫_𝕜‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal))
    (show (0 : ℝ) < (2 : ENNReal).toReal by norm_num) (b.repr z)
  rw [LinearIsometryEquiv.norm_map] at h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] using h

theorem summable_norm_sq (b : HilbertBasis ι 𝕜 F) (z : F) :
    Summable fun i => ‖⟪b i, z⟫_𝕜‖ ^ 2 := by
  have h := (lp.memℓp (b.repr z)).summable
    (show (0 : ℝ) < (2 : ENNReal).toReal by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] using h

/-- The finite projection `y ↦ ∑_{i ∈ S} ⟪b i, y⟫ • b i`. -/
def basisProj (b : HilbertBasis ι 𝕜 F) (S : Finset ι) : F →L[𝕜] F :=
  ∑ i ∈ S, (innerSL 𝕜 (b i)).smulRight (b i)

theorem basisProj_apply (b : HilbertBasis ι 𝕜 F) (S : Finset ι) (y : F) :
    basisProj b S y = ∑ i ∈ S, ⟪b i, y⟫_𝕜 • b i := by
  simp [basisProj]

theorem isCompactOperator_basisProj (b : HilbertBasis ι 𝕜 F) (S : Finset ι) :
    IsCompactOperator (basisProj b S) := by
  refine LinearMap.HasFiniteRange.isCompactOperator ?_
  have hfd : FiniteDimensional 𝕜 (Submodule.span 𝕜 ((fun i => b i) '' (S : Set ι))) :=
    FiniteDimensional.span_of_finite 𝕜 ((S.finite_toSet).image _)
  have hle : (basisProj b S).toLinearMap.range ≤
      Submodule.span 𝕜 ((fun i => b i) '' (S : Set ι)) := by
    rintro _ ⟨y, rfl⟩
    change basisProj b S y ∈ _
    rw [basisProj_apply]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  have := Submodule.finiteDimensional_of_le hle
  exact (Submodule.fg_iff_finiteDimensional _).mpr this

/-- Coefficients of `y - basisProj b S y`: zero on `S`, unchanged off `S`. -/
theorem inner_sub_basisProj [DecidableEq ι] (b : HilbertBasis ι 𝕜 F) (S : Finset ι) (y : F)
    (i : ι) :
    ⟪b i, y - basisProj b S y⟫_𝕜 = if i ∈ S then 0 else ⟪b i, y⟫_𝕜 := by
  rw [inner_sub_right, basisProj_apply, inner_sum]
  simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs <;> simp

/-- `‖y - P_S y‖²` is the tail of the squared coefficients off `S`. -/
theorem norm_sub_basisProj_sq [DecidableEq ι] (b : HilbertBasis ι 𝕜 F) (S : Finset ι) (y : F) :
    ‖y - basisProj b S y‖ ^ 2 = ∑' i, (if i ∈ S then 0 else ‖⟪b i, y⟫_𝕜‖ ^ 2) := by
  rw [norm_sq_eq_tsum b]
  congr 1
  ext i
  rw [inner_sub_basisProj]
  split_ifs <;> simp

/-- A bound on every finite coefficient sum off `S` bounds `‖y - P_S y‖²`. -/
theorem norm_sub_basisProj_sq_le (b : HilbertBasis ι 𝕜 F) (S : Finset ι) (y : F) {M : ℝ}
    (h : ∀ G : Finset ι, Disjoint G S → ∑ i ∈ G, ‖⟪b i, y⟫_𝕜‖ ^ 2 ≤ M) :
    ‖y - basisProj b S y‖ ^ 2 ≤ M := by
  classical
  rw [norm_sub_basisProj_sq]
  refine Real.tsum_le_of_sum_le (fun i => by split_ifs <;> positivity) fun G => ?_
  calc ∑ i ∈ G, (if i ∈ S then 0 else ‖⟪b i, y⟫_𝕜‖ ^ 2)
      = ∑ i ∈ G.filter (· ∉ S), ‖⟪b i, y⟫_𝕜‖ ^ 2 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all
    _ ≤ M := h _ (Finset.disjoint_left.mpr fun i hi => (Finset.mem_filter.mp hi).2)

end General

section Main

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [CompleteSpace F]

/-- **Compactness from uniformly small basis tails.** If for every `ε > 0` some finite `S` makes
every finite coefficient sum of `T x` off `S` at most `ε² ‖x‖²`, the real-linear map `T` into the
Hilbert space `F` is a compact operator. -/
theorem isCompactOperator_of_hilbertBasis_tail (b : HilbertBasis ι 𝕜 F) (T : E →L[ℝ] F)
    (h : ∀ ε > 0, ∃ S : Finset ι, ∀ (x : E) (G : Finset ι), Disjoint G S →
      ∑ i ∈ G, ‖⟪b i, T x⟫_𝕜‖ ^ 2 ≤ ε ^ 2 * ‖x‖ ^ 2) :
    IsCompactOperator T := by
  classical
  choose S hS using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  let Tn : ℕ → E →L[ℝ] F := fun n => ((basisProj b (S n)).restrictScalars ℝ).comp T
  have hTn : ∀ n, IsCompactOperator (Tn n) := fun n =>
    (isCompactOperator_basisProj b (S n)).comp_clm T
  refine isCompactOperator_of_tendsto (l := atTop) (F := Tn) ?_ (Eventually.of_forall hTn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hsq : ‖(Tn n - T) x‖ ^ 2 ≤ (1 / ((n : ℝ) + 1) * ‖x‖) ^ 2 := by
    have hx : (Tn n - T) x = -(T x - basisProj b (S n) (T x)) := by simp [Tn]
    rw [hx, norm_neg, mul_pow]
    exact norm_sub_basisProj_sq_le b (S n) (T x) (hS n x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end Main

end MathlibExt.Analysis.InnerProductSpace.CompactOfHilbertBasisTail
