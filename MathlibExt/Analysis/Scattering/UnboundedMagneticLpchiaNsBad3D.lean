/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D

/-!
# Lemma lpchia (d5c, piece e): the bad frames of the `N_σ` terms

Frozen in `a2/d5c/e/D5C_E_FREEZE.md`. For the two phase data `gsOne ψ N U P₁`, `gsOne ψ N U P₂`
of a pair in `HabMagClassR R`, the frames `U` where `Σₗ N_σ(∂ₗ gs)` of the two exceeds `L²`
(`nsBad`) have `rotRho`-mass `≤ C L⁻²`, uniformly in `N ≥ 1`, `L` and the pair (Chebyshev on
`habNs_avg_le_R`). Off `nsBad` each of the two sums is at most `L²`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Set Metric Real
open scoped ENNReal SchwartzMap
open UnboundedMagneticStability3D HabermanAveragedBourgain3D UnboundedMagneticA2AmpNorms3D
  UnboundedMagneticFrameAvg3D BoundedMagneticCalderonStatement3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The frames where the `N_σ` terms of the two phase data exceed `L²`. -/
def nsBad (ψ : 𝓢(R3, ℂ)) (σ N L : ℝ) (P₁ P₂ : MagPot) : Set Rot :=
  {U | ENNReal.ofReal (L ^ 2) < ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P₁)) +
    ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P₂))}

/-- **The bad frames have mass `≤ C L⁻²`**, uniformly in `N ≥ 1`, `L` and the pair; off them,
each potential's `Σₗ N_σ(∂ₗ gs)` is at most `L²`. -/
theorem nsBad_le_R (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∀ P₁ P₂ : MagPot,
      UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₁ →
      UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₂ →
      (∀ j, Measurable (P₁.A j)) → (∀ j x, R < ‖x‖ → P₁.A j x = 0) →
      (∀ j, Measurable (P₂.A j)) → (∀ j x, R < ‖x‖ → P₂.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N → ∀ L : ℝ, 0 < L →
        MeasurableSet (nsBad ψ σ N L P₁ P₂) ∧
        rotRho (nsBad ψ σ N L P₁ P₂) ≤ ENNReal.ofReal (C * L ^ (-(2 : ℝ))) ∧
        ∀ U ∉ nsBad ψ σ N L P₁ P₂, ∀ i : Fin 2,
          ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U (![P₁, P₂] i))) ≤
            ENNReal.ofReal (L ^ 2) := by
  obtain ⟨σ, C, hσ, hC, H⟩ := habNs_avg_le_R R ε₀ s t M hs hs1 ψ hψ1 hψs
  refine ⟨σ, 2 * C, hσ, by positivity, ?_⟩
  intro P₁ P₂ hP₁ hP₂ hm₁ hs₁ hm₂ hs₂ N hN L hL
  have hsupp : ∀ P : MagPot, (∀ j x, R < ‖x‖ → P.A j x = 0) →
      ∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0 := fun P h j x hx =>
    h j x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx)
  obtain ⟨hf₁, hi₁⟩ := H P₁ hP₁ hm₁ (hsupp P₁ hs₁) N hN
  obtain ⟨hf₂, hi₂⟩ := H P₂ hP₂ hm₂ (hsupp P₂ hs₂) N hN
  set f₁ := fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P₁)) with hf₁def
  set f₂ := fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P₂)) with hf₂def
  have hfm : Measurable fun U => f₁ U + f₂ U := Measurable.add (f := f₁) (g := f₂) hf₁ hf₂
  have hL2 : 0 < L ^ 2 := by positivity
  have hmeas : rotRho (nsBad ψ σ N L P₁ P₂) ≤ ENNReal.ofReal (2 * C * L ^ (-(2 : ℝ))) := by
    have hsub : nsBad ψ σ N L P₁ P₂ ⊆ {U | ENNReal.ofReal (L ^ 2) ≤ f₁ U + f₂ U} :=
      fun U hU => le_of_lt (show ENNReal.ofReal (L ^ 2) < f₁ U + f₂ U from hU)
    have hcheb := meas_ge_le_lintegral_div (μ := rotRho) hfm.aemeasurable
      (ENNReal.ofReal_pos.2 hL2).ne' ENNReal.ofReal_ne_top
    have hint : ∫⁻ U, f₁ U + f₂ U ∂rotRho ≤ ENNReal.ofReal (2 * C) := by
      rw [lintegral_add_left hf₁, two_mul, ENNReal.ofReal_add hC hC]
      exact add_le_add hi₁ hi₂
    calc rotRho (nsBad ψ σ N L P₁ P₂) ≤ rotRho {U | ENNReal.ofReal (L ^ 2) ≤ f₁ U + f₂ U} :=
          measure_mono hsub
      _ ≤ (∫⁻ U, f₁ U + f₂ U ∂rotRho) / ENNReal.ofReal (L ^ 2) := hcheb
      _ ≤ ENNReal.ofReal (2 * C) / ENNReal.ofReal (L ^ 2) := by gcongr
      _ = ENNReal.ofReal (2 * C * L ^ (-(2 : ℝ))) := by
          rw [← ENNReal.ofReal_div_of_pos hL2, Real.rpow_neg hL.le, div_eq_mul_inv]
          norm_cast
  have hgood : ∀ U ∉ nsBad ψ σ N L P₁ P₂, ∀ i : Fin 2,
      ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U (![P₁, P₂] i))) ≤
        ENNReal.ofReal (L ^ 2) := by
    intro U hU i
    have hle : f₁ U + f₂ U ≤ ENNReal.ofReal (L ^ 2) := not_lt.1 hU
    fin_cases i
    · exact le_trans le_self_add hle
    · exact le_trans le_add_self hle
  exact ⟨measurableSet_lt measurable_const hfm, hmeas, hgood⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
