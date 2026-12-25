/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.InnerProductSpace.HSRankBound

/-!
# A Bessel bound makes an operator compact

`BesselBound A M` (`HSRankBound`: `∑ⱼ ‖A vⱼ‖² ≤ M` for every finite orthonormal family) is the
Hilbert–Schmidt bound `‖A‖²_{𝔖₂} ≤ M`. This file proves the classical consequence that `A` is
compact (RC1 positive tail, infra piece for PT3; arXiv 2612.17170v3 §3, step (d)).

* `sum_le_of_besselBound`: `∑_{i ∈ s} ‖A bᵢ‖² ≤ M` over any finite part of a Hilbert basis.
* `norm_sub_partial_le`: if `∑_{i ∈ t} ‖A bᵢ‖² ≤ ε²` for every finite `t` disjoint from `s`, then
  `‖A x - ∑_{i ∈ s} ⟪bᵢ, x⟫ A bᵢ‖ ≤ ε ‖x‖` (Cauchy–Schwarz on the tail of the expansion of `x`).
* `isCompactOperator_of_besselBound`: `BesselBound A M → IsCompactOperator A`, as the norm limit
  of the finite-rank truncations `x ↦ ∑_{i ∈ s} ⟪bᵢ, x⟫ A bᵢ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.HSCompact

open ContinuousLinearMap Filter Topology
open scoped _root_.InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.HSRankBound

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace H] [CompleteSpace G] in
/-- A Bessel bound bounds the Hilbert–Schmidt sum over any finite part of a Hilbert basis. -/
theorem sum_le_of_besselBound {ι : Type*} (b : HilbertBasis ι 𝕜 H) {A : H →L[𝕜] G} {M : ℝ}
    (hA : BesselBound A M) (s : Finset ι) : ∑ i ∈ s, ‖A (b i)‖ ^ 2 ≤ M := by
  classical
  have hv : Orthonormal 𝕜 (fun j : Fin s.card => b (s.equivFin.symm j : ι)) :=
    b.orthonormal.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)
  have h := hA _ _ hv
  rw [Equiv.sum_comp s.equivFin.symm (fun i : s => ‖A (b (i : ι))‖ ^ 2),
    Finset.sum_coe_sort s (fun i => ‖A (b i)‖ ^ 2)] at h
  exact h

omit [CompleteSpace H] [CompleteSpace G] in
/-- **Tail bound.** If the Hilbert–Schmidt sum off `s` is at most `ε²`, the truncation of `A` to
`b|_s` is `ε`-close to `A`. -/
theorem norm_sub_partial_le {ι : Type*} (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] G) (s : Finset ι)
    {ε : ℝ} (hε : 0 ≤ ε) (ht : ∀ t : Finset ι, Disjoint t s → ∑ i ∈ t, ‖A (b i)‖ ^ 2 ≤ ε ^ 2)
    (x : H) : ‖A x - ∑ i ∈ s, ⟪b i, x⟫_𝕜 • A (b i)‖ ≤ ε * ‖x‖ := by
  classical
  set c : ι → 𝕜 := fun i => ⟪b i, x⟫_𝕜 with hc
  have hx : HasSum (fun i => c i • b i) x := by
    simpa only [hc, b.repr_apply_apply] using b.hasSum_repr x
  have hs : HasSum (fun i => if i ∈ s then c i • b i else 0) (∑ i ∈ s, c i • b i) := by
    convert hasSum_sum_of_ne_finset_zero (f := fun i => if i ∈ s then c i • b i else (0 : H))
      (s := s) (fun i hi => by simp [hi]) using 1
    · exact (Finset.sum_congr rfl fun i hi => by simp [hi]).symm
    · infer_instance
  have hd := (hx.sub hs).mapL A
  have hlim : A (x - ∑ i ∈ s, c i • b i) = A x - ∑ i ∈ s, c i • A (b i) := by
    simp [map_sub, map_sum, map_smul]
  rw [hlim] at hd
  have hf : ∀ i, A (c i • b i - if i ∈ s then c i • b i else 0) =
      if i ∈ s then 0 else c i • A (b i) := by
    intro i; split_ifs <;> simp
  simp only [hf] at hd
  refine le_of_tendsto' hd.norm fun t => ?_
  -- a finite partial sum: Cauchy–Schwarz on `t \ s`
  set u := t.filter (fun i => i ∉ s) with hu
  have hsum : ∑ i ∈ t, (if i ∈ s then 0 else c i • A (b i)) = ∑ i ∈ u, c i • A (b i) := by
    rw [hu, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
  rw [hsum]
  have hdisj : Disjoint u s := by
    rw [hu]; exact Finset.disjoint_left.mpr fun i hi his => (Finset.mem_filter.mp hi).2 his
  have hA := ht u hdisj
  have hB : ∑ i ∈ u, ‖c i‖ ^ 2 ≤ ‖x‖ ^ 2 := Orthonormal.sum_inner_products_le x b.orthonormal
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq u (fun i => ‖c i‖) (fun i => ‖A (b i)‖)
  have h0 : 0 ≤ ∑ i ∈ u, ‖c i‖ * ‖A (b i)‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ∑ i ∈ u, ‖c i‖ * ‖A (b i)‖ ≤ ε * ‖x‖ := by
    have hsq : (∑ i ∈ u, ‖c i‖ * ‖A (b i)‖) ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
      refine hCS.trans ?_
      rw [mul_pow, mul_comm (ε ^ 2)]
      exact mul_le_mul hB hA (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ h0 (mul_nonneg hε (norm_nonneg _)) two_ne_zero).mp hsq
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) hle)
  rw [norm_smul]

/-- The finite-rank truncation `x ↦ ∑_{i ∈ s} ⟪bᵢ, x⟫ A bᵢ`. -/
def truncHS {ι : Type*} (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] G) (s : Finset ι) : H →L[𝕜] G :=
  ∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (A (b i))

omit [CompleteSpace H] [CompleteSpace G] in
theorem truncHS_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] G) (s : Finset ι)
    (x : H) : truncHS b A s x = ∑ i ∈ s, ⟪b i, x⟫_𝕜 • A (b i) := by
  simp [truncHS, sum_apply]

omit [CompleteSpace H] [CompleteSpace G] in
theorem isCompactOperator_truncHS {ι : Type*} (b : HilbertBasis ι 𝕜 H) (A : H →L[𝕜] G)
    (s : Finset ι) : IsCompactOperator (truncHS b A s) := by
  classical
  unfold truncHS
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → G))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, FunLike.coe_add]
    refine IsCompactOperator.add ?_ ih
    have h1 : IsCompactOperator (innerSL 𝕜 (b i) : H →L[𝕜] 𝕜) :=
      isCompactOperator_of_locallyCompactSpace_dom _
    have h2 := h1.clm_comp ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (A (b i)))
    convert h2 using 1
    funext x; simp

/-- **A Bessel (Hilbert–Schmidt) bound gives a compact operator.** -/
theorem isCompactOperator_of_besselBound {A : H →L[𝕜] G} {M : ℝ} (hA : BesselBound A M) :
    IsCompactOperator A := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  have hsum : Summable (fun i => ‖A (b i)‖ ^ 2) :=
    summable_of_sum_le (fun i => sq_nonneg _) (sum_le_of_besselBound b hA)
  refine isCompactOperator_of_tendsto (l := atTop) (F := truncHS b A) ?_
    (Eventually.of_forall fun s => isCompactOperator_truncHS b A s)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hsum ((ε / 2) ^ 2) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop s₀] with s hs
  have ht : ∀ t : Finset w, Disjoint t s → ∑ i ∈ t, ‖A (b i)‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    intro t hts
    have h := hs₀ t (hts.mono_right hs)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h
    exact h.le
  rw [dist_comm, dist_eq_norm]
  have hop : ‖A - truncHS b A s‖ ≤ ε / 2 := by
    refine opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sub_apply, truncHS_apply]
    exact norm_sub_partial_le b A s (by positivity) ht x
  linarith

end MathlibExt.Analysis.InnerProductSpace.HSCompact
