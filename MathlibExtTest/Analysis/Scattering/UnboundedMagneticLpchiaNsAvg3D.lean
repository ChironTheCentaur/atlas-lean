/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaNsAvg3D`

Axiom guards for the frame average `habNs_avg_le` (A2 lpchia d4) and its two analytic inputs, a
check that `habNsWt` / `habNs` are the frozen definitions, and the frozen conclusion restated.
-/

open MeasureTheory Metric
open scoped ENNReal FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.habNs_avg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habNs_avg_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.habNs_avg_le_R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habNs_avg_le_R

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.lintegral_weight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_weight_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D.gag2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gag2_le

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `habNsWt` is the frozen weight (A2_NS_AVG_FREEZE.md), written out with the explicit basis. -/
example (V : R3 ≃ₗᵢ[ℝ] R3) (s : ℝ) (ξ : R3) :
    habNsWt V s ξ =
      (1 + inner ℝ (V (EuclideanSpace.single 0 1)) ξ ^ 2) ^ ((-1 + 2 * s) / 2) *
          (1 + inner ℝ (V (EuclideanSpace.single 1 1)) ξ ^ 2) ^ ((-1 + 2 * s) / 2) +
        (1 + inner ℝ (V (EuclideanSpace.single 0 1)) ξ ^ 2 +
          inner ℝ (V (EuclideanSpace.single 1 1)) ξ ^ 2) ^ (-1 + s) := rfl

/-- `habNs` is the frozen norm. -/
example (V : R3 ≃ₗᵢ[ℝ] R3) (s : ℝ) (h : R3 → ℂ) :
    habNs V s h = ∫⁻ ξ, ENNReal.ofReal (habNsWt V s ξ) * ‖𝓕 h ξ‖ₑ ^ 2 := rfl

/-- The frozen conclusion, restated (σ and C chosen once, before the pair, the frame and `N`). -/
example (ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∀ P : MagPot, HabMagClass ε₀ s t M P →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) (1 / 2) → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        Measurable (fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P))) ∧
        ∫⁻ U, ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P)) ∂rotRho ≤
          ENNReal.ofReal C :=
  habNs_avg_le ε₀ s t M hs hs1 ψ hψ1 hψs

/-- The same bound for the class at any `A`-support radius `R` (`HabMagClassR`). -/
example (R ε₀ s t M : ℝ) (hs : 0 < s) (hs1 : s < 1) (ψ : 𝓢(R3, ℂ))
    (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) (hψs : tsupport (ψ : R3 → ℂ) ⊆ closedBall 0 1) :
    ∃ σ C : ℝ, 0 < σ ∧ 0 ≤ C ∧ ∀ P : MagPot,
      MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D.HabMagClassR R ε₀ s t M P →
      (∀ j, Measurable (P.A j)) → (∀ j x, x ∉ closedBall (0 : R3) R → P.A j x = 0) →
      ∀ N : ℝ, 1 ≤ N →
        Measurable (fun U : Rot => ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P))) ∧
        ∫⁻ U, ∑ l : Fin 3, habNs (habV U) σ (pd l (gsOne ψ N U P)) ∂rotRho ≤
          ENNReal.ofReal C :=
  habNs_avg_le_R R ε₀ s t M hs hs1 ψ hψ1 hψs

/-- The weight bound at the exponent the frame average uses (`r = s/2`). -/
example {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : R3 → ℂ, Continuous g → HasCompactSupport g →
      (∀ z, 1 < ‖z‖ → g z = 0) →
      ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (2 * (s / 2)) + 1) * ‖𝓕 g ξ‖ₑ ^ (2 : ℝ) ≤ C * (1 + Qf s g) :=
  lintegral_weight_le (by positivity) (by linarith)
