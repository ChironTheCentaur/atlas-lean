/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsBad3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsBad3D`

Axiom guard for `nsBad_le_R` (A2 lpchia d5c, piece e), a check that `nsBad` is the frozen set,
and the frozen statement (`a2/d5c/e/D5C_E_FREEZE.md`) restated.
-/

open MeasureTheory Metric
open scoped ENNReal SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.nsBad_le_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsBad_le_R

example (ψ : 𝓢(R3, ℂ)) (σ N L : ℝ) (P₁ P₂ : MagPot) : nsBad ψ σ N L P₁ P₂ =
    {U | ENNReal.ofReal (L ^ 2) < ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P₁)) +
      ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P₂))} := rfl

example (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∀ P₁ P₂ : MagPot,
      MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₁ →
      MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₂ →
      (∀ j, Measurable (P₁.A j)) → (∀ j x, R < ‖x‖ → P₁.A j x = 0) →
      (∀ j, Measurable (P₂.A j)) → (∀ j x, R < ‖x‖ → P₂.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N → ∀ L : ℝ, 0 < L →
        MeasurableSet (nsBad ψ σ N L P₁ P₂) ∧
        rotRho (nsBad ψ σ N L P₁ P₂) ≤ ENNReal.ofReal (C * L ^ (-(2 : ℝ))) ∧
        ∀ U ∉ nsBad ψ σ N L P₁ P₂, ∀ i : Fin 2,
          ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U (![P₁, P₂] i))) ≤
            ENNReal.ofReal (L ^ 2) :=
  nsBad_le_R R ε₀ s t M hs hs1 ψ hψ1 hψs
