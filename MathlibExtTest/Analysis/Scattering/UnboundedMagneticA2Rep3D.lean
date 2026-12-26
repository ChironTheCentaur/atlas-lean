/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2Rep3D. -/

/-- `newtAlpha_eq`, as stated. -/
example {r : ℝ} (hr : 3 / 2 < r) : newtAlpha r = 2 - 3 / r := by
  apply newtAlpha_eq <;> assumption

/-- `a2Rep`, as stated. -/
example {r t : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t) (htr : t < 2 - 3 / r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f → MemLp f (ENNReal.ofReal r) volume →
      (∀ x, x ∉ closedBall (0 : R3) (1 / 2) → f x = 0) →
      (∀ φ : R3 → ℂ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖φ x‖ ≤ B) → (∃ B, ∀ j x, ‖pd j φ x‖ ≤ B) →
          ∫ x, f x * φ x = (∫ x, a2RepD0 f x * φ x) - ∑ j, ∫ x, a2RepD j f x * pd j φ x) ∧
      (Integrable (a2RepD0 f) ∧ MemLp (a2RepD0 f) 3 volume ∧
        ∀ j, Integrable (a2RepD j f) ∧ MemLp (a2RepD j f) 3 volume) ∧
      (∀ x, x ∉ closedBall (0 : R3) (3 / 4) → a2RepD0 f x = 0 ∧ ∀ j, a2RepD j f x = 0) ∧
      slobNorm t (a2RepD0 f) + ∑ j, slobNorm t (a2RepD j f) ≤
        C * eLpNorm f (ENNReal.ofReal r) volume := by
  apply a2Rep <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D.newtAlpha_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newtAlpha_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Rep3D.a2Rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2Rep

