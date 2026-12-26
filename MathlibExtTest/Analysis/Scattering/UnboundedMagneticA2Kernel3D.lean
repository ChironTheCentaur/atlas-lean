/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Real Set Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2Kernel3D. -/

/-- `lintegral_closedBall_rpow`, as stated. -/
example {b R : ℝ} (hb : b < 3) (hR : 0 < R) :
    ∫⁻ z, (closedBall (0 : R3) R).indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-b))) z =
      ENNReal.ofReal (4 * π) * ENNReal.ofReal (R ^ (3 - b) / (3 - b)) := by
  apply lintegral_closedBall_rpow <;> assumption

/-- `lintegral_compl_closedBall_rpow`, as stated. -/
example {a R : ℝ} (ha : 3 < a) (hR : 0 < R) :
    ∫⁻ z, (closedBall (0 : R3) R)ᶜ.indicator (fun z => ENNReal.ofReal (‖z‖ ^ (-a))) z =
      ENNReal.ofReal (4 * π) * ENNReal.ofReal (R ^ (3 - a) / (a - 3)) := by
  apply lintegral_compl_closedBall_rpow <;> assumption

/-- `norm_newtK_sub_le`, as stated. -/
example {z h : R3} (hzh : 2 * ‖h‖ ≤ ‖z‖) :
    ‖newtK (z + h) - newtK z‖ ≤ (4 * π)⁻¹ * (6 * ‖h‖ * (‖z‖ ^ 3)⁻¹) := by
  apply norm_newtK_sub_le <;> assumption

/-- `enorm_newtK_sub_le_domK`, as stated. -/
example (h z : R3) :
    ‖newtK (z + h) - newtK z‖ₑ ≤ domK h z := by
  apply enorm_newtK_sub_le_domK <;> assumption

/-- `lintegral_domK_rpow_le`, as stated. -/
example {q : ℝ} (hq1 : 1 < q) (hq : q < 3 / 2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : R3, h ≠ 0 →
      ∫⁻ z, domK h z ^ q ≤ C * ENNReal.ofReal (‖h‖ ^ (3 - 2 * q)) := by
  apply lintegral_domK_rpow_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D.lintegral_closedBall_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_closedBall_rpow

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D.lintegral_compl_closedBall_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_compl_closedBall_rpow

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D.norm_newtK_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_newtK_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D.enorm_newtK_sub_le_domK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_newtK_sub_le_domK

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Kernel3D.lintegral_domK_rpow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_domK_rpow_le

