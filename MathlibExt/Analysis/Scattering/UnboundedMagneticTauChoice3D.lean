/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

/-!
# The choice of `τ` and the bad set of frames (Theorem A, A1d)

Finitely many nonnegative quantities `Zᵢ(τ, U)`, jointly measurable, with `τ`-and-`U` averages
`∫_{[T,2T]} ∫_{O(3)} Zᵢ ≤ T mᵢ`. The first moment method picks one `τ ∈ [T, 2T]`, and Markov's
inequality then gives `Haar{U : Zᵢ(τ, U) > Lᵢ for some i} ≤ Σᵢ mᵢ / Lᵢ`. If `|J(r, U)| ≤ η`
whenever every `Zᵢ(τ, U) ≤ Lᵢ`, this is MS7's `HabStep2Bound` (PAPER_STEP Step 3, "Good set").
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι]

/-- **Markov over finitely many quantities.** -/
theorem rotRho_exists_gt_le (Z : ι → Rot → ℝ≥0∞) (hZ : ∀ i, Measurable (Z i)) (L : ι → ℝ≥0∞)
    (hL0 : ∀ i, L i ≠ 0) (hLt : ∀ i, L i ≠ ⊤) :
    rotRho {U | ∃ i, L i < Z i U} ≤ ∑ i, (∫⁻ U, Z i U ∂rotRho) / L i := by
  rw [ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (measure_mono (s := {U | L i < Z i U}) (t := {U | L i ≤ Z i U})
    fun U (hU : L i < Z i U) => hU.le).trans
    (meas_ge_le_lintegral_div (hZ i).aemeasurable (hL0 i) (hLt i))

/-- **The choice of `τ`** (first moment method in `τ`, then Markov in `U`). -/
theorem exists_tau_good {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i) :
    ∃ τ ∈ Icc T (2 * T), rotRho {U | ∃ i, L i < Z i τ U} ≤ ∑ i, m i / L i := by
  set μ : Measure ℝ := volume.restrict (Icc T (2 * T)) with hμ
  have hμu : μ univ = ENNReal.ofReal T := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Icc]; congr 1; ring
  have hTne : ENNReal.ofReal T ≠ 0 := by simpa using hT
  have hμ0 : μ ≠ 0 := fun h => hTne (by rw [← hμu, h]; rfl)
  have hmeas : ∀ i, Measurable fun τ => ∫⁻ U, Z i τ U ∂rotRho := fun i =>
    (hZ i).lintegral_prod_right'
  set f : ℝ → ℝ≥0∞ := fun τ => ∑ i, (∫⁻ U, Z i τ U ∂rotRho) / L i with hf
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ => (hmeas i).div_const _
  have hN : μ (Icc T (2 * T))ᶜ = 0 := by
    rw [hμ, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  obtain ⟨τ, hτ, hle⟩ := exists_notMem_null_le_laverage hμ0 hfm.aemeasurable hN
  refine ⟨τ, not_not.1 hτ, (rotRho_exists_gt_le (fun i => Z i τ) (fun i => ?_) L hL0 hLt).trans
    (hle.trans ?_)⟩
  · exact (hZ i).comp (measurable_const.prodMk measurable_id)
  rw [laverage_eq, hμu, hf, lintegral_finsetSum _ fun i _ => (hmeas i).div_const _,
    ENNReal.div_le_iff hTne ENNReal.ofReal_ne_top, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (hmeas i)]
  exact (mul_le_mul_left (hm i) _).trans_eq (by ring)

/-- **From good frames to `HabStep2Bound`.** If, for `τ ∈ [T, 2T]`, `|J(r, U)| ≤ η` (`0 < r ≤ ρ`)
whenever every `Zᵢ(τ, U) ≤ Lᵢ`, and `Σᵢ mᵢ / Lᵢ ≤ β`, then `HabStep2Bound Hh ρ η β`. -/
theorem habStep2Bound_of_good {T : ℝ} (hT : 0 < T) (Z : ι → ℝ → Rot → ℝ≥0∞)
    (hZ : ∀ i, Measurable (Function.uncurry (Z i))) (m L : ι → ℝ≥0∞) (hL0 : ∀ i, L i ≠ 0)
    (hLt : ∀ i, L i ≠ ⊤)
    (hm : ∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i)
    (Hh : Fin 3 → R3 → ℂ) {ρ η β : ℝ} (hβ : ∑ i, m i / L i ≤ ENNReal.ofReal β)
    (hJ : ∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) → ‖habJ Hh r U‖ ≤ η) :
    HabStep2Bound Hh ρ η β := by
  obtain ⟨τ, hτ, hbad⟩ := exists_tau_good hT Z hZ m L hL0 hLt hm
  refine ⟨toMeasurable rotRho {U | ∃ i, L i < Z i τ U}, measurableSet_toMeasurable _ _, ?_,
    fun r hr U hU => hJ τ hτ r hr U fun i => ?_⟩
  · rw [measure_toMeasurable]; exact hbad.trans hβ
  · by_contra h
    exact hU (subset_toMeasurable _ _ ⟨i, not_le.1 h⟩)

end MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
