/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.MixedDiff
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Rung D2: mollification preserves mixed-difference bounds

For an integrable `G` and a continuous compactly supported `ψ`, the mixed difference of
`x ↦ ∫ ψ t G (x - t)` is the average of the mixed differences of `G`
(`mdiff_convolution`). With a normed bump `ψ = φ.normed μ` (`φ.rOut ≤ ε`) this gives
`mdiff_convolution_bound`: if `|Δ_h G (y)| ≤ K` for every `y ∈ ball x ε`, then
`|Δ_h (ψ ⋆ G) (x)| ≤ K`. Smoothness of `ψ ⋆ G` and its pointwise convergence to `G` at continuity
points are Mathlib's (`HasCompactSupport.contDiff_convolution_left`,
`ContDiffBump.convolution_tendsto_right`).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.SepAnalytic

open Finset Metric MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E]
  {μ : Measure E}

omit [MeasurableNeg E] in
/-- Mixed differences of an integrable function are integrable. -/
theorem integrable_mdiff [μ.IsAddRightInvariant] {G : E → ℝ} (hG : Integrable G μ) :
    ∀ {m : ℕ} (h : Fin m → E), Integrable (mdiff G h) μ
  | 0, _ => hG
  | m + 1, h => by
    have ih := integrable_mdiff hG (Fin.init h)
    exact (ih.comp_add_right (h (Fin.last m))).sub ih

/-- Mixed differences commute with convolution against a bounded measurable kernel. -/
theorem mdiff_convolution [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {G ψ : E → ℝ} (hG : Integrable G μ) (hψm : AEStronglyMeasurable ψ μ) {C : ℝ}
    (hψb : ∀ t, ‖ψ t‖ ≤ C) :
    ∀ {m : ℕ} (h : Fin m → E) (x : E),
      mdiff (fun y => ∫ t, ψ t * G (y - t) ∂μ) h x = ∫ t, ψ t * mdiff G h (x - t) ∂μ
  | 0, _, _ => rfl
  | m + 1, h, x => by
    have hint : ∀ y, Integrable (fun t => ψ t * mdiff G (Fin.init h) (y - t)) μ := fun y =>
      ((integrable_mdiff hG (Fin.init h)).comp_sub_left y).bdd_mul hψm
        (Filter.Eventually.of_forall hψb)
    rw [mdiff_succ, mdiff_convolution hG hψm hψb (Fin.init h),
      mdiff_convolution hG hψm hψb (Fin.init h), ← integral_sub (hint _) (hint _)]
    congr 1
    funext t
    rw [mdiff_succ, sub_add_eq_add_sub]
    ring

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Rung D2.** A normed bump of radius `≤ ε` averages mixed differences over `ball x ε`. -/
theorem mdiff_convolution_bound [μ.IsAddHaarMeasure] [μ.IsNegInvariant] {G : E → ℝ}
    (hG : Integrable G μ) (φ : ContDiffBump (0 : E)) {ε : ℝ} (hε : φ.rOut ≤ ε) {m : ℕ}
    (h : Fin m → E) (x : E) {K : ℝ} (hK : ∀ y ∈ ball x ε, |mdiff G h y| ≤ K) :
    |mdiff (fun y => ∫ t, φ.normed μ t * G (y - t) ∂μ) h x| ≤ K := by
  obtain ⟨C, hC⟩ := (φ.continuous_normed (μ := μ)).bounded_above_of_compact_support
    (φ.hasCompactSupport_normed (μ := μ))
  rw [mdiff_convolution hG (φ.continuous_normed (μ := μ)).aestronglyMeasurable hC h x,
    ← Real.norm_eq_abs]
  calc ‖∫ t, φ.normed μ t * mdiff G h (x - t) ∂μ‖ ≤ ∫ t, φ.normed μ t * K ∂μ := by
        refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const K)
          (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : φ.normed μ t = 0
        · simp [ht]
        · have hts : t ∈ ball (0 : E) φ.rOut := by
            rw [← φ.support_normed_eq (μ := μ)]; exact ht
          have hy : x - t ∈ ball x ε := by
            rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
            rw [mem_ball, dist_zero_right] at hts
            exact hts.trans_le hε
          rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hK _ hy) (φ.nonneg_normed t)
    _ = K := by rw [integral_mul_const, φ.integral_normed, one_mul]

end StatMech.Ising.Scaling.SepAnalytic
