/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D (bdd_lip_of_far newtAlpha_eq memLp_three_of_slob)
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2RepR3D. -/

/-- `a2RepR`, as stated. -/
example {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t) (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → MemLp f (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) (R) → f x = 0) →
      (∀ φ : R3 → ℂ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖φ x‖ ≤ B) → (∃ B, ∀ j x, ‖pd j φ x‖ ≤ B) →
          ∫ x, f x * φ x = (∫ x, a2RepD0R hR0 hR f x * φ x) - ∑ j, ∫ x, a2RepDR hR0 hR j f x * pd j φ x) ∧
      (Integrable (a2RepD0R hR0 hR f) ∧ MemLp (a2RepD0R hR0 hR f) 3 volume ∧
        ∀ j, Integrable (a2RepDR hR0 hR j f) ∧ MemLp (a2RepDR hR0 hR j f) 3 volume) ∧
      (∀ x, x ∉ closedBall (0 : R3) ((R + 3) / 4) → a2RepD0R hR0 hR f x = 0 ∧ ∀ j, a2RepDR hR0 hR j f x = 0) ∧
      slobNorm t (a2RepD0R hR0 hR f) + ∑ j, slobNorm t (a2RepDR hR0 hR j f) ≤
        C * eLpNorm f (ENNReal.ofReal r) volume := by
  apply a2RepR <;> assumption

/-- `a2ChiR_one`, as stated. -/
example {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {x : R3} (hx : ‖x‖ ≤ (R + 1) / 2) : (a2ChiR hR0 hR) x = 1 := by
  apply a2ChiR_one <;> assumption

/-- `a2ChiR_far`, as stated. -/
example {R : ℝ} (hR0 : 0 < R) (hR : R < 1) {x : R3} (hx : (R + 3) / 4 < ‖x‖) : (a2ChiR hR0 hR) x = 0 := by
  apply a2ChiR_far <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D.a2RepR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2RepR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D.a2ChiR_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2ChiR_one

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2RepR3D.a2ChiR_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2ChiR_far

