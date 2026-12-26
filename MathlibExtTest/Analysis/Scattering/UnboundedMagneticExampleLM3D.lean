/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D

/-! Statement freeze and axiom audit for UnboundedMagneticExampleLM3D. -/

/-- `exists_poincare_sq`, as stated. -/
example : ∃ KP : ℝ, 0 ≤ KP ∧ ∀ U : hSpace,
    ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2 := by
  apply exists_poincare_sq <;> assumption

/-- `bForm_coercive`, as stated. -/
example {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P) (hKP : 0 ≤ KP)
    (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) (U : hSpace) :
    ‖U‖ ^ 2 ≤ 4 * (1 + KP) * bForm ha hP U U := by
  apply bForm_coercive <;> assumption

/-- `exists_h10_solve`, as stated. -/
example {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    (hKP : 0 ≤ KP) (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) {f : E3 → ℂ} {F : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2 volume) (hF : ∀ j, MemLp (F j) 2 volume) :
    ∃ z Gz, IsH10B z Gz ∧
      (∀ w Gw, IsH10B w Gw → magForm P z Gz w Gw = rhsC' f F w Gw) ∧
      h1NormB z Gz ≤ 4 * (1 + KP) * rhsC hf hF := by
  apply exists_h10_solve (a := a) (KP := KP) (P := P) <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D.exists_poincare_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_poincare_sq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D.bForm_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bForm_coercive

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D.exists_h10_solve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_h10_solve

