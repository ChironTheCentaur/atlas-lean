/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Mult3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D

/-! Statement freeze and axiom audit for UnboundedMagneticExampleBump3D. -/

/-- `gagl_le_of_far`, as stated. -/
example {t M L R : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) {ψ : R3 → ℂ}
    (hψb : ∀ x, ‖ψ x‖ ≤ M) (hψL : ∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖)
    (hψ0 : ∀ x, x ∉ closedBall (0 : R3) R → ψ x = 0) :
    gagl t ψ ≤ 2 * volume (closedBall (0 : R3) R) * ∫⁻ z, multK t M L z := by
  apply gagl_le_of_far <;> assumption

/-- `eq_zero_of_isMagSolB_small`, as stated. -/
example {P : MagPot} {a KP : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    (hKP : 0 ≤ KP) (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) {u : R3 → ℂ} {Gu : Fin 3 → R3 → ℂ}
    (h0 : IsH10B u Gu) (hs : IsMagSolB P u Gu) : u =ᵐ[volume] 0 := by
  apply eq_zero_of_isMagSolB_small (a := a) (KP := KP) (P := P) <;> assumption

/-- `exists_habMagClass_exPot`, as stated. -/
example {ε₀ s t M : ℝ} (hε : 0 < ε₀) (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hM : 0 < M) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam, 0 ≤ lam → lam ≤ lam₀ → HabMagClass ε₀ s t M (exPot lam) := by
  apply exists_habMagClass_exPot <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D.gagl_le_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gagl_le_of_far

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D.eq_zero_of_isMagSolB_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_isMagSolB_small

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticExampleBump3D.exists_habMagClass_exPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habMagClass_exPot

