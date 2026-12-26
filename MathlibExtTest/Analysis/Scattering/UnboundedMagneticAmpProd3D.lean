/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Metric
open scoped InnerProductSpace
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D

/-! Statement freeze and axiom audit for UnboundedMagneticAmpProd3D. -/

/-- `cauchyPhase_neg`, as stated. -/
example (ζ0 : Fin 3 → ℂ) (g : R3 → ℂ) (x : R3) :
    cauchyPhase ζ0 (fun y => -g y) x = -cauchyPhase ζ0 g x := by
  apply cauchyPhase_neg <;> assumption

/-- `jKer_eq_twist`, as stated. -/
example (r : ℝ) (U : Rot) (x : R3) :
    jKer r U x =
      Complex.exp (Complex.I * ((⟪-(2 * Real.pi * r) • rotU U (bv 2), x⟫_ℝ : ℝ) : ℂ)) := by
  apply jKer_eq_twist <;> assumption

/-- `amp_prod_eq`, as stated. -/
example (r : ℝ) (U : Rot) {g₁ g₂ χ₁ χ₂ : R3 → ℂ} (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) {ρ : ℝ} (hρ₁ : ∀ z, ρ < ‖z‖ → g₁ z = 0)
    (hρ₂ : ∀ z, ρ < ‖z‖ → g₂ z = 0) {x : R3} (hχ₁ : χ₁ x = 1) (hχ₂ : χ₂ x = 1) :
    (jKer r U x * (χ₁ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g₁ x))) *
        (χ₂ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => -g₂ y) x)) =
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => g₁ y - g₂ y) x) *
        jKer r U x := by
  apply amp_prod_eq <;> assumption

/-- `integral_amp_err_eq_zero`, as stated. -/
example (r : ℝ) (U : Rot) (G : R3 → ℂ) {g₁ g₂ χ₁ χ₂ : R3 → ℂ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) {ρ : ℝ} (hρ₁ : ∀ z, ρ < ‖z‖ → g₁ z = 0)
    (hρ₂ : ∀ z, ρ < ‖z‖ → g₂ z = 0) (hχ₁ : ∀ x ∈ ball (0 : R3) 1, χ₁ x = 1)
    (hχ₂ : ∀ x ∈ ball (0 : R3) 1, χ₂ x = 1) :
    ∫ x, G x * ((jKer r U x * (χ₁ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g₁ x))) *
        (χ₂ x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => -g₂ y) x)) -
      Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (fun y => g₁ y - g₂ y) x) *
        jKer r U x) ∂μB = 0 := by
  apply integral_amp_err_eq_zero <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D.cauchyPhase_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchyPhase_neg

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D.jKer_eq_twist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jKer_eq_twist

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D.amp_prod_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms amp_prod_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticAmpProd3D.integral_amp_err_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_amp_err_eq_zero

