/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatPoincare3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ScatPoincare3D`
-/

open MathlibExt.Analysis.Scattering.ScatPoincare3D

/-- The norm form follows from the squared form: `√(100/F²) = 10/F`. -/
example (F : ℝ) (hF : 0 < F) : √(100 / F ^ 2) = 10 / F := by
  rw [show (100 : ℝ) / F ^ 2 = (10 / F) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- The control at `F = 0` is stated for the same chart and weight where the bound holds for
every `F > 0`. -/
example : (∀ F : ℝ, 0 < F → ∀ v, flatChart.IsTestField v →
      ∫ z, ‖v z‖ ^ 2 ∂flatChart.measureF 2 ≤
        100 / F ^ 2 * ∫ z, ‖flatChart.dsF F v z‖ ^ 2 ∂flatChart.measureF 2) ∧
    ¬ ∃ C : ℝ, ∀ v, flatChart.IsTestField v →
      ∫ z, ‖v z‖ ^ 2 ∂flatChart.measureF 2 ≤
        C * ∫ z, ‖flatChart.dsF 0 v z‖ ^ 2 ∂flatChart.measureF 2 :=
  ⟨fun _ hF _ hv => flat_scat_poincare hF hv, poincare_fails_at_zero⟩

/-- The cut-off Killing fields are test fields and are not zero. -/
example : flatChart.IsTestField (killField 1) := isTestField_killField one_pos

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.scat_poincare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_poincare

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.scat_poincare_norm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_poincare_norm

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.polar_aligned'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_aligned

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.polar_scat_poincare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_scat_poincare

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.witness_scat_poincare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_scat_poincare

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.flat_scat_poincare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flat_scat_poincare

/--
info: 'MathlibExt.Analysis.Scattering.ScatPoincare3D.poincare_fails_at_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poincare_fails_at_zero
