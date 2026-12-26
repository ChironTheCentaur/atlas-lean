/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2Div3D. -/

/-- `integral_newtK_pd`, as stated. -/
example {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ) {R : ℝ} (hR : 0 < R)
    (hψR : ∀ x, R < ‖x‖ → ψ x = 0) (y : R3) :
    ∫ z, ∑ j, ((newtK z j : ℝ) : ℂ) * pd j ψ (y + z) = -ψ y := by
  apply integral_newtK_pd <;> assumption

/-- `lintegral_newtK_ball_le`, as stated. -/
example (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y : R3,
      ∫⁻ x, (closedBall (0 : R3) R).indicator (fun x => ‖newtK (x - y)‖ₑ) x ≤ C := by
  apply lintegral_newtK_ball_le <;> assumption

/-- `integral_mul_eq_neg_sum_newtConv`, as stated. -/
example {f : R3 → ℂ} (hfm : Measurable f) (hf : Integrable f)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ) {R : ℝ} (hR : 0 < R) (hψR : ∀ x, R < ‖x‖ → ψ x = 0) :
    ∫ x, f x * ψ x = -∑ j, ∫ x, newtConv j f x * pd j ψ x := by
  apply integral_mul_eq_neg_sum_newtConv <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D.integral_newtK_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_newtK_pd

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D.lintegral_newtK_ball_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_newtK_ball_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Div3D.integral_mul_eq_neg_sum_newtConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mul_eq_neg_sum_newtConv

