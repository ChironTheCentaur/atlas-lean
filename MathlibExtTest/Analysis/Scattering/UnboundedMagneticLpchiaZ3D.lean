/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaZ3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaZ3D`

Axiom guards for `lpchia_c_terms_le` and `habZ_avg_le_R` (A2 lpchia d5c, piece c), a check that
`zBad` is the frozen set, and both frozen statements (`a2/d5c/c/D5C_C_FREEZE.md`) restated.
-/

open MeasureTheory Metric
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.lpchia_c_terms_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lpchia_c_terms_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.habZ_avg_le_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habZ_avg_le_R

example (ψ : R3 → ℂ) (N Rχ L : ℝ) (P₁ P₂ : MagPot) : zBad ψ N Rχ L P₁ P₂ =
    {U | L < habZ ψ N U P₁ Rχ ∨ L < habZ ψ N U P₂ Rχ} := rfl

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (D₀ : ℝ) {χ ψ : 𝓢(R3, ℂ)}
    (hχc : HasCompactSupport (χ : R3 → ℂ)) {Rχ : ℝ} (hRχ : 1 ≤ Rχ)
    (hχs : tsupport (χ : R3 → ℂ) ⊆ closedBall 0 Rχ)
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal ≤ D₀ →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (ρ r : ℝ), |r| ≤ ρ →
        (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => (χ : R3 → ℂ) x * (jKer r U x *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ^ 2) ∧
        (∑ l, ∫⁻ ξ, ‖𝓕 (pd l fun y => dbarEc (rotHabFrame U) (χ : R3 → ℂ) y * (jKer r U y *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) y))) ξ‖ₑ ^ 2) ≤
          ENNReal.ofReal ((C * (1 + ρ) * (1 + habZ ψ N U P Rχ)) ^ 2) :=
  lpchia_c_terms_le hs hs1 D₀ hχc hRχ hχs hψ1 hψs

example (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) {Rχ : ℝ} (hRχ : 1 ≤ Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P₁ P₂ : MagPot,
      MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₁ →
      MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P₂ →
      (∀ j, Measurable (P₁.A j)) → (∀ j x, R < ‖x‖ → P₁.A j x = 0) →
      (∀ j, Measurable (P₂.A j)) → (∀ j x, R < ‖x‖ → P₂.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        (∀ i : Fin 2, Measurable (fun U => habZ ψ N U (![P₁, P₂] i) Rχ) ∧
          ∫⁻ U, ENNReal.ofReal (habZ ψ N U (![P₁, P₂] i) Rχ ^ 2) ∂rotRho ≤ ENNReal.ofReal C) ∧
        ∀ L : ℝ, 0 < L → MeasurableSet (zBad ψ N Rχ L P₁ P₂) ∧
          rotRho (zBad ψ N Rχ L P₁ P₂) ≤ ENNReal.ofReal (C * L ^ (-(2 : ℝ))) :=
  habZ_avg_le_R R ε₀ s t M hs hs1 ψ hψ1 hψs hRχ
