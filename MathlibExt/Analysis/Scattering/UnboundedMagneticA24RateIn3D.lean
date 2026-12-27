/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Export3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D

/-!
# A2's two exports from one (rung A2-4, export)

Theorem A is **possibly new**; this file is A2's input to it, not the theorem.

The class at radius `1/2` lies inside the class at radius `4/5` (`habMagClassR_mono`), so the curl
half's export `HabA2RateIn` (`C4Bridge3D`, block at `Rb = 9/10`) follows from the `q` half's export
`HabA2RateInR (4/5)` (`QPairRate3D`) at the same `θ, ψ` (`habA2RateIn_of_R`). With
`habA2RateInR_of_HQ` (`A24Export3D`), both come from the named input (f) `HQStmtR` alone
(`habA2Exports_of_HQ`), in exactly the form `UnboundedMagneticA3Q3D.habThmAInputs_of_a2` takes.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Bridge3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairRate3D

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The class grows with the radius. -/
theorem habMagClassR_mono {R R' ε₀ s t M : ℝ} (h : R ≤ R') {P : MagPot}
    (hP : HabMagClassR R ε₀ s t M P) : HabMagClassR R' ε₀ s t M P := by
  obtain ⟨hA3, hAs, hsl, hg0, hg, hg0s, hgs, hslt, hq, hu⟩ := hP
  refine ⟨hA3, fun j => ?_, hsl, hg0, hg, hg0s, hgs, hslt, fun φ hφ hd => ?_, hu⟩
  · filter_upwards [hAs j] with x hx hx'
    exact hx fun hm => hx' (closedBall_subset_closedBall h hm)
  · exact hq φ hφ (hd.mono_right (closedBall_subset_closedBall h))

theorem repFactsR_of_repFacts {P : MagPot} (h : RepFacts P) : RepFactsR (4 / 5) P := by
  obtain ⟨hm, hA, hg0, hg⟩ := h
  exact ⟨hm, fun j x hx => hA j x (by linarith), hg0, hg⟩

/-- **The curl half's export from the `q` half's.** -/
theorem habA2RateIn_of_R {s t ε₀ M : ℝ} {θ : 𝓢(E3, ℂ)} {ψ : E3 → ℂ}
    (h : HabA2RateInR (4 / 5) s t ε₀ M θ ψ) : HabA2RateIn s t ε₀ M θ ψ := by
  obtain ⟨C, cA, T₀, n, hC, hcA, hT₀, H⟩ := h
  exact ⟨C, cA, T₀, n, hC, hcA, hT₀, fun P₁ P₂ h₁ h₂ r₁ r₂ =>
    H P₁ P₂ (habMagClassR_mono (by norm_num) ((habMagClassR_half _ _ _ _ _).2 h₁))
      (habMagClassR_mono (by norm_num) ((habMagClassR_half _ _ _ _ _).2 h₂))
      (repFactsR_of_repFacts r₁) (repFactsR_of_repFacts r₂)⟩

/-- **Both A2 exports from the named input (f)**, in the form of `habThmAInputs_of_a2`'s `hA2`
(any `εA > 0`; here `εA = 1`). -/
theorem habA2Exports_of_HQ (θ : 𝓢(E3, ℂ))
    {χ ψ ψ' : 𝓢(E3, ℂ)} (hχc : HasCompactSupport (χ : E3 → ℂ))
    (hχ1 : ∀ x ∈ closedBall (0 : E3) 2, χ x = 1) {Rχ : ℝ}
    (hχs : tsupport (χ : E3 → ℂ) ⊆ closedBall 0 Rχ) {Rθ : ℝ} (hθ0 : ∀ x : E3, Rθ ≤ ‖x‖ → θ x = 0)
    (hχθ : ∀ x ∈ ball (0 : E3) Rθ, χ x = 1)
    (hψc : HasCompactSupport (ψ : E3 → ℂ)) (hψr : ∀ x, conj (ψ x) = ψ x) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1)
    (hψs : tsupport (ψ : E3 → ℂ) ⊆ closedBall 0 1) (hψ0 : ∀ x : E3, 9 / 10 ≤ ‖x‖ → ψ x = 0)
    (hψ'c : HasCompactSupport (ψ' : E3 → ℂ)) (hψ'1 : ∀ x ∈ ball (0 : E3) (9 / 10), ψ' x = 1)
    (hψ's : tsupport (ψ' : E3 → ℂ) ⊆ closedBall 0 1)
    (hHQ : ∀ s ε₀ : ℝ, 1 / 3 < s → s < 1 → 0 ≤ ε₀ →
      UnboundedMagneticA24Export3D.HQStmtR s ε₀ θ ψ) :
    ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ εA : ℝ, 0 < εA ∧ ∀ t M : ℝ, 0 < t → t < 1 →
      HabA2RateIn s t εA M θ ψ ∧ HabA2RateInR (4 / 5) s t εA M θ ψ := by
  intro s hs hs1
  refine ⟨1, one_pos, fun t M _ _ => ?_⟩
  have hR : HabA2RateInR (4 / 5) s t 1 M θ ψ :=
    UnboundedMagneticA24Export3D.habA2RateInR_of_HQ hs hs1 zero_le_one θ hχc hχ1 hχs hθ0 hχθ hψc
      hψr hψ1 hψs hψ0 hψ'c hψ'1 hψ's (hHQ s 1 hs hs1 zero_le_one)
  exact ⟨habA2RateIn_of_R hR, hR⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticA24RateIn3D
