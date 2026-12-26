/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

/-!
# Choosing the CGO parameter and the bad frames for the q step

Row q3 of Haberman's Theorem A. The q analogue of `UnboundedMagneticA1Wire2_3D.habStep2Bound_of_good2`:
bad sets over `(τ, U) ∈ [T, 2T] × O(3)` (families `Z i`) and frame averages at each `τ`
(families `W k`) give one `τ` and one bad set of frames off which a pointwise bound for
`q̂(r U e₃)` holds, i.e. `HabStep6Bound`. The proof is the original with `habJ` replaced by
`q̂(r U e₃)`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQGood2_3D

open MeasureTheory Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **`HabStep6Bound` from `(τ, U)` bad sets and per-`τ` frame averages.** -/
theorem habStep6Bound_of_good2 {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i)
    (W : κ → ℝ → Rot → ℝ≥0∞) (hW : ∀ k τ, Measurable (W k τ)) (m' L' : κ → ℝ≥0∞)
    (hL0' : ∀ k, L' k ≠ 0) (hLt' : ∀ k, L' k ≠ ⊤)
    (hm' : ∀ k, ∀ τ ∈ Icc T (2 * T), ∫⁻ U, W k τ U ∂rotRho ≤ m' k)
    (qh : R3 → ℂ) {ρ η β : ℝ}
    (hβ : ∑ i, m i / L i + ∑ k, m' k / L' k ≤ ENNReal.ofReal β)
    (hq : ∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) →
      (∀ k, W k τ U ≤ L' k) → ‖qh (r • rotU U (bv 2))‖ ≤ η) :
    HabStep6Bound qh ρ η β := by
  obtain ⟨τ, hτ, hbad⟩ := exists_tau_good hT Z hZ m L hL0 hLt hm
  have hbad' := rotRho_exists_gt_le (fun k => W k τ) (fun k => hW k τ) L' hL0' hLt'
  set B := {U | ∃ i, L i < Z i τ U} ∪ {U | ∃ k, L' k < W k τ U}
  refine ⟨toMeasurable rotRho B, measurableSet_toMeasurable _ _, ?_,
    fun r hr U hU => hq τ hτ r hr U (fun i => ?_) (fun k => ?_)⟩
  · rw [measure_toMeasurable]
    refine (measure_union_le _ _).trans ((add_le_add hbad (hbad'.trans ?_)).trans hβ)
    exact Finset.sum_le_sum fun k _ => ENNReal.div_le_div_right (hm' k τ hτ) _
  · by_contra h
    exact hU (subset_toMeasurable _ _ (Or.inl ⟨i, not_le.1 h⟩))
  · by_contra h
    exact hU (subset_toMeasurable _ _ (Or.inr ⟨k, not_le.1 h⟩))

end MathlibExt.Analysis.Scattering.UnboundedMagneticQGood2_3D
