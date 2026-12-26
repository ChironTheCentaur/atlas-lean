/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticClassR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQBlockR3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepData3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D

/-! Statement freeze and axiom audit for UnboundedMagneticQPairSmall3D. -/

/-- `habPairSmall`, as stated. -/
example {R ε₀ s t M r : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hs : 1 / 3 < s)
    (hs1 : s < 1) (ht : 0 < t) (hts : t < s) (hr : 3 / 2 < r) (hr3 : r < 3) (h2r : 3 ≤ 2 * r)
    (h2r' : 2 * r < 3 + 3 * s) (hε₀ : 0 ≤ ε₀) (hM : 0 ≤ M) :
    ∃ D θ θ' u₁ u₂ : ℝ, 0 ≤ D ∧ 0 < θ ∧ 0 < θ' ∧ 0 < u₁ ∧ 0 < u₂ ∧
      ∀ P₁ P₂ : MagPot, HabMagClassR R ε₀ s t M P₁ → HabMagClassR R ε₀ s t M P₂ →
      (∀ j, Measurable (P₁.A j)) → (∀ j, Measurable (P₂.A j)) →
      (∀ j x, R < ‖x‖ → P₁.A j x = 0) → (∀ j x, R < ‖x‖ → P₂.A j x = 0) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ j, eLpNorm (potDiff P₁ P₂ j) 2 volume ≤ ENNReal.ofReal ε) →
        (∀ j, slobNorm ((1 / 3 + s) / 2) (potDiff P₁ P₂ j) ≤ ENNReal.ofReal (D * ε ^ (θ * u₂))) ∧
        eLpNorm (a2Sq P₁ P₂) (ENNReal.ofReal r) volume ≤ ENNReal.ofReal (D * ε ^ θ') ∧
        (∀ j, slobNorm t (potDiff P₁ P₂ j) ≤ ENNReal.ofReal (D * ε ^ (θ * u₁))) ∧
        2 * ∑ j, eLpNorm (potDiff P₁ P₂ j) 3 volume ≤ ENNReal.ofReal (D * ε ^ θ) ∧
        magHDat P₁ P₂ ≤ ENNReal.ofReal (D * ε ^ θ) ∧
        (∀ U, ∫ x, ‖jDot U (potDiff P₁ P₂) x‖ ∂μB ≤ D * ε) := by
  apply habPairSmall <;> assumption

/-- `slobNorm_small`, as stated. -/
example {s t' : ℝ} (ht0 : 0 < t') (hts : t' < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ f : R3 → ℂ,
      AEStronglyMeasurable f volume → ∀ K₃ Ks : ℝ≥0∞,
      eLpNorm f 3 volume ≤ ENNReal.ofReal (ε ^ (1 / 3 : ℝ)) * K₃ → slobNorm s f ≤ Ks →
        slobNorm t' f ≤ ENNReal.ofReal (ε ^ (1 / 3 * ((s - t') / s))) *
          (K₃ + (C * (Ks ^ (3 : ℝ) + K₃ ^ (3 : ℝ))) ^ (1 / 3 : ℝ)) := by
  apply slobNorm_small <;> assumption

/-- `eLpNorm_interp`, as stated. -/
example {q p : ℝ} (hq : 2 < q) (hqp : q < p) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f (ENNReal.ofReal q) volume ≤
      eLpNorm f 2 volume ^ (2 * (p - q) / (p - 2) / q) *
        eLpNorm f (ENNReal.ofReal p) volume ^ ((q - 2 * (p - q) / (p - 2)) / q) := by
  apply eLpNorm_interp <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D.habPairSmall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairSmall

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D.slobNorm_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_small

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticQPairSmall3D.eLpNorm_interp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_interp

