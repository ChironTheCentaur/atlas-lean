/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.Energy

/-!
# Parametric integrals of `C²` families on `Fin d → ℝ` (rung V2b, generic part)

* `clm_eq_sum_smulRight`, `norm_clm_le_sum`: a continuous linear map on `Fin d → ℝ` is the sum of
  its basis values against the coordinate projections; its norm is at most the sum of their norms
  (sup norm on the domain).
* `aestronglyMeasurable_pderiv_param`: `s ↦ ∂ₖ (G s) x` is a.e.-strongly measurable when every
  `s ↦ G s y` is and `G s` is differentiable at `x` for a.e. `s` (difference quotients along
  `1/(n+1)`).
* `hasFDerivAt_integral_param`: differentiation under the integral with domination of the
  partial derivatives.
* `contDiff_two_integral_param`: if `G s` is `C²` for a.e. `s` and `G`, `∂G`, `∂²G` are dominated by
  integrable functions, then `∫ G s · dμ` is `C²` with first and second partials the integrals of
  those of `G s`. (Proved one level at a time through `ℝ`-valued partials: nested continuous
  linear maps on `Fin d → ℝ` hit instance-synthesis failures here, so `fderiv` of `fderiv` is
  never integrated.)
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open MathlibExt.Probability.FokkerPlanck

namespace MathlibExt.GameTheory.MFGUniqueness


variable {d : ℕ}

local notation "E" => (Fin d → ℝ)

lemma norm_proj_le' (k : Fin d) : ‖(ContinuousLinearMap.proj k : E →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa using norm_le_pi_norm v k

/-- A continuous linear map on `Fin d → ℝ` is determined by its values on the basis. -/
lemma clm_eq_sum_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E →L[ℝ] F) :
    φ = ∑ k, (ContinuousLinearMap.proj k : E →L[ℝ] ℝ).smulRight (φ (Pi.single k 1)) := by
  classical
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (Pi.single k (v k) : E) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp, map_smul]

lemma norm_clm_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] F) :
    ‖φ‖ ≤ ∑ k, ‖φ (Pi.single k 1)‖ := by
  conv_lhs => rw [clm_eq_sum_smulRight φ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_proj_le' k)

lemma pderiv_pderiv_eq_fderiv_fderiv {g : E → ℝ} {y : E} (hdf : DifferentiableAt ℝ (fderiv ℝ g) y)
    (k l : Fin d) :
    pderiv l (pderiv k g) y = fderiv ℝ (fderiv ℝ g) y (Pi.single l 1) (Pi.single k 1) := by
  unfold pderiv
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

/-- Measurability of a partial derivative in a parameter, by difference quotients. -/
theorem aestronglyMeasurable_pderiv_param {μ : Measure ℝ} {g : ℝ → E → ℝ} (k : Fin d) (x : E)
    (hm : ∀ y, AEStronglyMeasurable (fun s => g s y) μ)
    (hd : ∀ᵐ s ∂μ, DifferentiableAt ℝ (g s) x) :
    AEStronglyMeasurable (fun s => pderiv k (g s) x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) s => ((n : ℝ) + 1) * (g s (x + ((n : ℝ) + 1)⁻¹ • Pi.single k 1) - g s x))
    (fun n => ((hm _).sub (hm _)).const_mul _) ?_
  filter_upwards [hd] with s hs
  have hT := (hasDerivAt_line k hs).tendsto_slope_zero
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero]; positivity
  have := hT.comp hr
  refine this.congr fun n => ?_
  simp [smul_eq_mul]


/-- **Differentiation under a parametric integral** on `Fin d → ℝ`, with partial-derivative
domination. -/
theorem hasFDerivAt_integral_param {μ : Measure ℝ} {G : ℝ → E → ℝ}
    (hdiff : ∀ᵐ s ∂μ, ∀ y, DifferentiableAt ℝ (G s) y)
    (hm : ∀ y, AEStronglyMeasurable (fun s => G s y) μ)
    {b₀ b₁ : ℝ → ℝ} (hb₀ : Integrable b₀ μ) (hb₁ : Integrable b₁ μ)
    (h₀ : ∀ᵐ s ∂μ, ∀ y, |G s y| ≤ b₀ s)
    (h₁ : ∀ᵐ s ∂μ, ∀ y k, |pderiv k (G s) y| ≤ b₁ s) (y : E) :
    HasFDerivAt (fun y => ∫ s, G s y ∂μ) (∫ s, fderiv ℝ (G s) y ∂μ) y ∧
      Integrable (fun s => fderiv ℝ (G s) y) μ ∧
      AEStronglyMeasurable (fun s => fderiv ℝ (G s) y) μ ∧
      ∀ᵐ s ∂μ, ∀ y, ‖fderiv ℝ (G s) y‖ ≤ d * b₁ s := by
  classical
  have hD₁eq : ∀ s y, fderiv ℝ (G s) y = ∑ k, pderiv k (G s) y •
      (ContinuousLinearMap.proj k : E →L[ℝ] ℝ) := fun s y => by
    conv_lhs => rw [clm_eq_sum_smulRight (fderiv ℝ (G s) y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    ext v; simp [pderiv, mul_comm]
  have hm₁' : ∀ y k, AEStronglyMeasurable (fun s => pderiv k (G s) y) μ := fun y k =>
    aestronglyMeasurable_pderiv_param k y hm (hdiff.mono fun s hs => hs y)
  have hm₁ : ∀ y, AEStronglyMeasurable (fun s => fderiv ℝ (G s) y) μ := fun y => by
    simp_rw [hD₁eq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hm₁' y k).smul_const _
  have hB₁ : ∀ᵐ s ∂μ, ∀ y, ‖fderiv ℝ (G s) y‖ ≤ d * b₁ s := by
    filter_upwards [h₁] with s hs y
    refine (norm_clm_le_sum _).trans ?_
    have : ∀ k : Fin d, ‖fderiv ℝ (G s) y (Pi.single k 1)‖ ≤ b₁ s := fun k => by
      simpa [pderiv, Real.norm_eq_abs] using hs y k
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => this k
  refine ⟨?_, (hb₁.const_mul d).mono' (hm₁ y) (hB₁.mono fun s hs => hs y), hm₁ y, hB₁⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
    (Eventually.of_forall fun y' => hm y') (hb₀.mono' (hm y) (h₀.mono fun s hs => by
      simpa [Real.norm_eq_abs] using hs y)) (hm₁ y)
    (hB₁.mono fun s hs y' _ => hs y') (hb₁.const_mul d)
    (hdiff.mono fun s hs y' _ => (hs y').hasFDerivAt)

/-- **Parametric integrals of `C²` families.** If `G s` is `C²` for a.e. `s`, measurable in `s`,
and `G`, its first and second partial derivatives are dominated by integrable `b₀, b₁, b₂`, then
`y ↦ ∫ G s y dμ` is `C²` and its first and second partials are the integrals of those of `G s`. -/
theorem contDiff_two_integral_param {μ : Measure ℝ} {G : ℝ → E → ℝ}
    (hG : ∀ᵐ s ∂μ, ContDiff ℝ 2 (G s))
    (hm : ∀ y, AEStronglyMeasurable (fun s => G s y) μ)
    {b₀ b₁ b₂ : ℝ → ℝ} (hb₀ : Integrable b₀ μ) (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ)
    (h₀ : ∀ᵐ s ∂μ, ∀ y, |G s y| ≤ b₀ s)
    (h₁ : ∀ᵐ s ∂μ, ∀ y k, |pderiv k (G s) y| ≤ b₁ s)
    (h₂ : ∀ᵐ s ∂μ, ∀ y k l, |pderiv l (pderiv k (G s)) y| ≤ b₂ s) :
    ContDiff ℝ 2 (fun y => ∫ s, G s y ∂μ) ∧
      (∀ y k, pderiv k (fun y => ∫ s, G s y ∂μ) y = ∫ s, pderiv k (G s) y ∂μ) ∧
      (∀ y k l, pderiv l (pderiv k (fun y => ∫ s, G s y ∂μ)) y =
        ∫ s, pderiv l (pderiv k (G s)) y ∂μ) := by
  classical
  set F : E → ℝ := fun y => ∫ s, G s y ∂μ with hF
  have hdiff : ∀ᵐ s ∂μ, ∀ y, DifferentiableAt ℝ (G s) y := hG.mono fun s hs y =>
    hs.differentiable (by norm_num) y
  have hGk : ∀ k, ∀ᵐ s ∂μ, ContDiff ℝ 1 (pderiv k (G s)) := fun k =>
    hG.mono fun s hs => contDiff_pderiv (n := 1) k (hs.of_le (by norm_num))
  have hm₁' : ∀ k y, AEStronglyMeasurable (fun s => pderiv k (G s) y) μ := fun k y =>
    aestronglyMeasurable_pderiv_param k y hm (hdiff.mono fun s hs => hs y)
  have L0 := fun y => hasFDerivAt_integral_param hdiff hm hb₀ hb₁ h₀ h₁ y
  have L1 := fun k y => hasFDerivAt_integral_param (G := fun s => pderiv k (G s))
    ((hGk k).mono fun s hs y => hs.differentiable one_ne_zero y) (hm₁' k) hb₁ hb₂
    (h₁.mono fun s hs y => hs y k) (h₂.mono fun s hs y l => hs y k l) y
  set Fk : Fin d → E → ℝ := fun k y => ∫ s, pderiv k (G s) y ∂μ with hFk
  have hp1 : ∀ y k, pderiv k F y = Fk k y := fun y k => by
    unfold pderiv
    rw [(L0 y).1.fderiv, ContinuousLinearMap.integral_apply (L0 y).2.1]
    rfl
  have hFkC : ∀ k, ContDiff ℝ 1 (Fk k) := fun k => by
    refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, fun y => (L1 k y).1⟩
    refine continuous_of_dominated (fun y => (L1 k y).2.2.1) (fun y => (L1 k 0).2.2.2.mono
      fun s hs => hs y) (hb₂.const_mul d) ?_
    exact (hGk k).mono fun s hs => hs.continuous_fderiv one_ne_zero
  have hfd : ∀ y, HasFDerivAt F (∑ k, Fk k y • (ContinuousLinearMap.proj k : E →L[ℝ] ℝ)) y :=
    fun y => by
      refine (L0 y).1.congr_fderiv ?_
      conv_lhs => rw [clm_eq_sum_smulRight (∫ s, fderiv ℝ (G s) y ∂μ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hp1 y k]
      ext v
      have hfF : fderiv ℝ F y = ∫ s, fderiv ℝ (G s) y ∂μ := (L0 y).1.fderiv
      simp [pderiv, hfF, mul_comm]
  have hC2 : ContDiff ℝ 2 F := by
    have h := (contDiff_succ_iff_hasFDerivAt (n := 1)).2
      ⟨fun y => ∑ k, Fk k y • (ContinuousLinearMap.proj k : E →L[ℝ] ℝ),
        ContDiff.sum fun k _ => (hFkC k).smul contDiff_const, hfd⟩
    exact h.of_le (by norm_num)
  refine ⟨hC2, hp1, fun y k l => ?_⟩
  have : pderiv k F = Fk k := funext fun z => hp1 z k
  rw [this]
  unfold pderiv
  rw [(L1 k y).1.fderiv, ContinuousLinearMap.integral_apply (L1 k y).2.1]
  rfl

end MathlibExt.GameTheory.MFGUniqueness
