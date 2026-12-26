/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Real Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2Newton3D. -/

/-- `lintegral_newtK_conv_cube_le`, as stated. -/
example {r R : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (_hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : R3 → ℝ≥0∞, Measurable F →
      (∀ y, y ∉ closedBall (0 : R3) R → F y = 0) →
      ∫⁻ x, (∫⁻ y, ‖newtK (x - y)‖ₑ * F y) ^ (3 : ℝ) ≤ C * (∫⁻ y, F y ^ r) ^ (3 / r) := by
  apply lintegral_newtK_conv_cube_le <;> assumption

/-- `gagliardo_le`, as stated. -/
example {g : R3 → ℂ} (hg : Measurable g) {t α : ℝ} (ht : 0 < t) (htα : t < α)
    {A B : ℝ≥0∞}
    (hA : ∀ h : R3, h ≠ 0 → ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (3 : ℝ) ≤ A * ENNReal.ofReal (‖h‖ ^ (3 * α)))
    (hB : ∀ h : R3, h ≠ 0 → ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ (3 : ℝ) ≤ B) :
    ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) ≤
      A * (ENNReal.ofReal (4 * π) * ENNReal.ofReal (1 ^ (3 - (3 + 3 * t - 3 * α)) /
        (3 - (3 + 3 * t - 3 * α)))) +
      B * (ENNReal.ofReal (4 * π) * ENNReal.ofReal (1 ^ (3 - (3 + 3 * t)) / (3 + 3 * t - 3))) := by
  apply gagliardo_le <;> assumption

/-- `newtConv_translate_le`, as stated. -/
example (j : Fin 3) {r R : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (hR : 0 < R) :
    ∃ C0 : ℝ≥0∞, C0 ≠ ⊤ ∧ ∃ Cd : ℝ≥0∞, Cd ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f →
      (∀ y, y ∉ closedBall (0 : R3) R → f y = 0) → ∫⁻ y, ‖f y‖ₑ ^ r ≠ ⊤ →
      (∫⁻ x, ‖newtConv j f x‖ₑ ^ (3 : ℝ) ≤ C0 * (∫⁻ y, ‖f y‖ₑ ^ r) ^ (3 / r)) ∧
      ∀ h : R3, h ≠ 0 → ∫⁻ x, ‖newtConv j f (x + h) - newtConv j f x‖ₑ ^ (3 : ℝ) ≤
        (Cd * (∫⁻ y, ‖f y‖ₑ ^ r) ^ (3 / r)) * ENNReal.ofReal (‖h‖ ^ (3 * newtAlpha r)) := by
  apply newtConv_translate_le <;> assumption

/-- `slobNorm_newtConv_le`, as stated. -/
example (j : Fin 3) {r t R : ℝ} (hr : 3 / 2 < r) (hr3 : r < 3) (ht : 0 < t)
    (htr : t < newtAlpha r) (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, Measurable f →
      (∀ y, y ∉ closedBall (0 : R3) R → f y = 0) →
      slobNorm t (newtConv j f) ≤ C * eLpNorm f (ENNReal.ofReal r) volume := by
  apply slobNorm_newtConv_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D.lintegral_newtK_conv_cube_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_newtK_conv_cube_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D.gagliardo_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gagliardo_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D.newtConv_translate_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newtConv_translate_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Newton3D.slobNorm_newtConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_newtConv_le

