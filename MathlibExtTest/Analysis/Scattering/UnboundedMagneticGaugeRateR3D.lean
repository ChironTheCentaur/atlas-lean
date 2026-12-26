/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeRateR3D

/-!
# Tests for `UnboundedMagneticGaugeClassR3D` and `UnboundedMagneticGaugeRateR3D`

Axiom guards for the class facts of the gauged `P₂′` and of `P₁.clean` at `A`-support radius
`4/5`, the `W^{σ,3}` order monotonicity, the twelve `HabRateNorms` fields, and the rate bundle;
the bundle's statement is restated.
-/

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.habGaugeP_classR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGaugeP_classR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.HabMagClass.clean_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabMagClass.clean_facts

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.HabMagClassR.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabMagClassR.mono

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.uniq_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniq_gauge

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.slobNorm_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.slobNorm_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_conj

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.habRateNorms_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habRateNorms_of_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D.habGaugeP_rate_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGaugeP_rate_bundle

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The rate bundle, restated. -/
example {s t r : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (hr : 3 ≤ 2 * r) (hrs : 2 * r < 3 + 3 * s) :
    ∃ c K : ℝ, 0 ≤ c ∧ 0 ≤ K ∧ ∀ {ε₀ M R₀ : ℝ} {P₁ P₂ : MagPot}, 0 ≤ ε₀ → 0 ≤ M →
      HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ → 4 / 5 ≤ R₀ →
      MagCoeff P₁ R₀ → MagCoeff P₂ R₀ → ∀ S : Finset ℤ,
      (HabMagClassR (4 / 5) (c * ε₀) s t M (habGaugeP P₁ P₂ S) ∧
        (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
        (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) ∧
        ∑ j, slobNorm s (fun x => ((habGaugeP P₁ P₂ S).negA.A j x : ℂ)) ≤
          ENNReal.ofReal (c * ε₀) ∧
        MagCoeff (habGaugeP P₁ P₂ S) R₀ ∧
        (habGaugeP P₁ P₂ S).g0 = P₂.g0 ∧ (habGaugeP P₁ P₂ S).g = P₂.g) ∧
      (HabMagClassR (4 / 5) ε₀ s t M P₁.clean ∧ (∀ j, Measurable (P₁.clean.A j)) ∧
        (∀ j x, 4 / 5 < ‖x‖ → P₁.clean.A j x = 0) ∧
        ∑ j, slobNorm s (fun x => (P₁.clean.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
        ∑ j, slobNorm s (fun x => (P₁.clean.negA.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ ∧
        MagCoeff P₁.clean R₀ ∧ P₁.clean.g0 = P₁.g0 ∧ P₁.clean.g = P₁.g) ∧
      HabRateNorms s (min t s) (K * ((1 + c) * ε₀ + M + ((1 + c) * ε₀ + M) ^ 2))
        P₁.clean (habGaugeP P₁ P₂ S) ∧
      (∀ j, eLpNorm (fun x => (P₁.clean.A j x : ℂ)) (ENNReal.ofReal (2 * r)) volume ≤
        ENNReal.ofReal (K * ((1 + c) * ε₀ + M + ((1 + c) * ε₀ + M) ^ 2))) ∧
      (∀ j, eLpNorm (fun x => ((habGaugeP P₁ P₂ S).A j x : ℂ)) (ENNReal.ofReal (2 * r))
        volume ≤ ENNReal.ofReal (K * ((1 + c) * ε₀ + M + ((1 + c) * ε₀ + M) ^ 2))) :=
  habGaugeP_rate_bundle hs0 hs1 ht0 hr hrs

/-- `W^{σ,3}` order monotonicity, restated. -/
example {τ σ : ℝ} (hτ : 0 < τ) (hτσ : τ ≤ σ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, AEStronglyMeasurable f volume →
      slobNorm τ f ≤ C * slobNorm σ f :=
  slobNorm_le_of_le hτ hτσ
