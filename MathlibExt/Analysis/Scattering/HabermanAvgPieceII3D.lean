/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import MathlibExt.Analysis.Scattering.HabermanAvgQavgRot3D

/-!
# Unbounded magnetic stability: pieces `II` and `IV` of Haberman's Lemma aq, averaged

Haberman, arXiv 1512.01580, Lemma aq, pieces `II`, `IV` (`magnetic-paper.tex` l.753-776).

First step (this part): the **support shift**. Multiplying by an amplitude cut `β` with Fourier
support in `‖η‖ ≤ r` moves Fourier supports by at most `r`, so against `w = 𝓕⁻ W` with `W`
supported on `S` one may cut `𝓕 f` to any set `T ⊇ S + closedBall 0 r`:
`tri (𝓕⁻ G) β w = tri (𝓕⁻ (T.indicator G)) β w` (`tri_fourierInv_indicator_eq`).
This is Haberman's identity `Q_μ(a_{≤μ} q_λ) = Q_μ(a_{≤μ} Q_{≪μ} q_λ)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `𝓕(conj β · 𝓕⁻ W)(ξ) = ∫ W(ζ) conj(𝓕 β (ζ - ξ))` (Fubini; `β`, `W` integrable). -/
theorem fourier_conj_mul_fourierInv {β W : R3 → ℂ} (hβ : Integrable β) (hW : Integrable W)
    (ξ : R3) :
    𝓕 (fun x => conj (β x) * 𝓕⁻ W x) ξ = ∫ ζ, W ζ * conj (𝓕 β (ζ - ξ)) := by
  set G : R3 → R3 → ℂ := fun x ζ => phase (inner ℝ x (ζ - ξ)) * (conj (β x) * W ζ)
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h0 : Integrable (fun q : R3 × R3 => conj (β q.1) * W q.2) (volume.prod volume) :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hβ).mul_prod hW
    refine h0.bdd_mul (c := 1) ?_ ?_
    · exact (continuous_phase.comp (by fun_prop :
        Continuous fun q : R3 × R3 => inner ℝ q.1 (q.2 - ξ))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun q => (norm_phase _).le
  have h1 : ∀ x, phase (-inner ℝ x ξ) * (conj (β x) * 𝓕⁻ W x) = ∫ ζ, G x ζ := by
    intro x
    rw [fourierInv_eq_phase, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [G]
    rw [inner_sub_right, sub_eq_add_neg, phase_add, real_inner_comm ζ x]
    ring
  have h2 : ∀ ζ, ∫ x, G x ζ = W ζ * conj (𝓕 β (ζ - ξ)) := by
    intro ζ
    rw [fourier_eq_phase, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [G, map_mul, conj_phase, neg_neg]
    ring
  rw [fourier_eq_phase]
  calc ∫ x, phase (-inner ℝ x ξ) * (conj (β x) * 𝓕⁻ W x) = ∫ x, ∫ ζ, G x ζ :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∫ ζ, ∫ x, G x ζ := integral_integral_swap hG
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall h2)

/-- The product vanishes on the Fourier side off `T ⊇ S + closedBall 0 r`. -/
theorem fourier_conj_mul_fourierInv_eq_zero {β W : R3 → ℂ} (hβ : Integrable β)
    (hW : Integrable W) {r : ℝ} (hβr : ∀ η, r < ‖η‖ → 𝓕 β η = 0) {S T : Set R3}
    (hWS : ∀ ζ, ζ ∉ S → W ζ = 0) (hT : ∀ ζ ∈ S, ∀ ξ, ‖ζ - ξ‖ ≤ r → ξ ∈ T) {ξ : R3}
    (hξ : ξ ∉ T) :
    𝓕 (fun x => conj (β x) * 𝓕⁻ W x) ξ = 0 := by
  rw [fourier_conj_mul_fourierInv hβ hW]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ S
  · have : r < ‖ζ - ξ‖ := lt_of_not_ge fun h => hξ (hT ζ hζ ξ h)
    simp [hβr _ this]
  · simp [hWS ζ hζ]

/-- **Support shift**: if `𝓕 (conj β · w)` vanishes off `T`, the `q`-side may be cut to `T`. -/
theorem tri_fourierInv_indicator_eq {G β w : R3 → ℂ} (hG : Integrable G)
    (hh : Integrable fun x => conj (β x) * w x) {T : Set R3} (hTm : MeasurableSet T)
    (hT : ∀ ξ, ξ ∉ T → 𝓕 (fun x => conj (β x) * w x) ξ = 0) :
    tri (𝓕⁻ G) β w = tri (𝓕⁻ (T.indicator G)) β w := by
  have key : ∀ H : R3 → ℂ, Integrable H →
      tri (𝓕⁻ H) β w = conj (∫ ξ, 𝓕 (fun x => conj (β x) * w x) ξ * conj (H ξ)) := by
    intro H hH
    rw [← integral_mul_conj_fourierInv hh hH, ← integral_conj, tri]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [key G hG, key _ (hG.indicator hTm)]
  congr 2
  funext ξ
  by_cases hξ : ξ ∈ T
  · simp [hξ]
  · simp [hT ξ hξ]

end MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
