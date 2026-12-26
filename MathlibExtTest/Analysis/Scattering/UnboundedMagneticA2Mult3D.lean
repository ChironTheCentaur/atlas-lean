/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2Mult3D. -/

/-- `gagl_mul_le`, as stated. -/
example {t M L : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M) (hL : 0 ≤ L) {ψ : R3 → ℂ}
    (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) {g : R3 → ℂ}
    (hg : Measurable g) :
    gagl t (fun x => ψ x * g x) ≤ 4 * ENNReal.ofReal (M ^ 3) * gagl t g +
      4 * (∫⁻ z, multK t M L z) * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ) := by
  apply gagl_mul_le <;> assumption

/-- `slobNorm_mul_le`, as stated. -/
example {t M L : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ψ : R3 → ℂ}, (∀ x, ‖ψ x‖ ≤ M) →
      (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → ∀ {g : R3 → ℂ}, Measurable g →
      slobNorm t (fun x => ψ x * g x) ≤ C * slobNorm t g := by
  apply slobNorm_mul_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D.gagl_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gagl_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D.slobNorm_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slobNorm_mul_le

